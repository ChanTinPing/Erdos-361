#!/usr/bin/env python3
"""Render archived mathematical worksheets as a nine-section proof supplement.

Requires Python 3, Pandoc, and the companion evidence packet.
Usage: python make-supplement.py --evidence ../evidence
"""
from argparse import ArgumentParser
from hashlib import sha1
from pathlib import Path
import json
import re
import subprocess

PLAN = [
    ("S1", r"The two-layer exception at $c_7=9/56$", [
        "61fa0c52369bb679eb36c8dd7738da48116b3313"]),
    ("S2", r"The crossing $c_6=4/21$", [
        "07e7327a5591cc2b271aa70698f107ef655db9af"]),
    ("S3", r"The crossing $c_5=7/30$", [
        "84dabad365fd8795373115ad746e1bc37922b300"]),
    ("S4", r"The crossing $79/280$", [
        "888feb699d0cbe8eb318c272f053d9843127f747"]),
    ("S5", r"The crossing $921/3080$", [
        "f63d38143475967c439abcd0449568c361934146"]),
    ("S6", r"The crossing $67/220$", [
        "126678b501b7f363274c2c798e854321182eb8e8",
        "e0fdcd6786e6c9ca7252e99620e3972a1d8ab0a4",
        "9bf5c500f75e4ac6f8f966597f0be0fa6b400736",
        "c91989144e610f89fb94597340b4bf71013069bb",
        "1674637ef7e4977b9233fae074b3b94e7b427c88"]),
    ("S7", r"The crossing $23/60$", [
        "505b9732dc92edd4b5533f6f9c198acd47ab7b26",
        "fb8aac6a08e092357e98dde160fb4cc9b6dd4677",
        "59b6ace11e6ca9c7ab9901e9a0a15c1beeee5225",
        "ac70089f39a6f283076a55cbd16d03e611e31b12"]),
    ("S8", r"The crossing $59/140$", [
        "045b3f877dca93f7e4b335b262f74d6ee084a5a0",
        "e7c7a448d942797098b6be1b633b15eb3eab6e22",
        "2f7caaba4ad0e789ec0acee62c3cc4e00b835516",
        "4a5a96a2b4d595ff387afed301700ccbbcdf3623",
        "1631da428d57a41e7d3766d9e6c8461ba566b86f",
        "48331fabcf531bf9fe48199a4cb79bc7bc2db56a",
        "53355dee7e0640de559e78b2c35def94f2d18ae1",
        "9ca64597837b3a19c3e59df4b583c92dfe6465af"]),
    ("S9", r"The crossing $37/84$", [
        "82d329982efbfdccf9967cd23fa4bdc41f60ff8f",
        "483043027d907ff4ab599266ddc6931d56375586",
        "cbbd8fd658f6998dda5a80d6215273047f074011",
        "76aaf13cce08484ba07855bb2acab5c7a421f451",
        "7854be8b11b3148139e71f1b555754d00c20a574",
        "189c1b298a85a75dd3d65bc7832e8ab8543ce876"]),
]
TRANSLITERATION = str.maketrans({"‑": "-", " ": " ", " ": " "})


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--evidence", type=Path, default=Path("../evidence"))
    p.add_argument("--output", type=Path, default=Path("build/supplement-body.tex"))
    args = p.parse_args()
    entries = json.loads((args.evidence / "manifest.json").read_text())
    body = []
    for label, title, refs in PLAN:
        body.append(r"\clearpage" + "\n" + rf"\section*{{{label}. {title}}}")
        body.append(rf"\addcontentsline{{toc}}{{section}}{{{label}. {title}}}")
        for ref in refs:
            matches = [m for m in entries if m["ref"] == ref and m["path"].endswith(".md")]
            if len(matches) != 1:
                raise SystemExit(f"expected one worksheet at {ref}; found {matches}")
            m = matches[0]
            raw = (args.evidence / "sources" / ref / m["path"]).read_bytes()
            blob = sha1(f"blob {len(raw)}\0".encode("ascii") + raw).hexdigest()
            if blob != m["git_blob"]:
                raise SystemExit(f"Git blob mismatch in {m['path']}")
            body.append(r"\par\medskip\noindent " +
                        rf"\href{{{m['url']}}}{{Immutable worksheet (\texttt{{{ref[:8]}}})}}"+r".\par")
            fragment = subprocess.run(
                ["pandoc", "-f", "markdown+tex_math_single_backslash+raw_tex-yaml_metadata_block",
                 "-t", "latex", "--shift-heading-level-by=1", "--no-highlight", "--wrap=none"],
                input=raw.decode("utf-8").translate(TRANSLITERATION),
                text=True, encoding="utf-8", capture_output=True, check=True,
            ).stdout
            # Scope implicit heading anchors to their worksheet.
            fragment = re.sub(r"\\label\{([^{}]+)\}", lambda m: "\\label{"+ref[:8]+"-"+m[1]+"}", fragment)
            fragment = re.sub(r"\\hypertarget\{([^{}]+)\}", lambda m: "\\hypertarget{"+ref[:8]+"-"+m[1]+"}", fragment)
            def wrap_display(m):
                content = m[1].strip()
                prefixes = ("I_3=", "17/14\\le\\beta", "(395/318", "(5/4,5/42,5/42),\\ (5/4,5/42,17/84)")
                if not content.startswith(prefixes):
                    return m[0]
                lines = [z.strip().removesuffix(r"\quad").strip()
                         for z in content.splitlines() if z.strip()]
                return "\\[\n\\begin{gathered}\n" + (" " + r"\\" + "\n").join(lines) + "\n\\end{gathered}\n\\]"
            fragment = re.sub(r"\\\[([\s\S]*?)\\\]", wrap_display, fragment)
            fragment = re.sub(
                r"\\\(\\texttt\{(OPENBLAS[^{}]*) python (verify-cap-37-84-four-layer-boxes\.py all)\}\\\)",
                lambda m: "\\par\\noindent\\texttt{"+m[1]+"}\\par\\noindent\\texttt{python "+m[2]+"}\\par",
                fragment,
            )
            fraglines = fragment.splitlines()
            for i in range(1, len(fraglines)):
                if fraglines[i].lstrip().startswith("[") and fraglines[i-1].rstrip().endswith(r"\\"):
                    fraglines[i] = "{}" + fraglines[i]
            body.append("\n".join(fraglines))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text("\n\n".join(body) + "\n", encoding="utf-8")
    print(f"Wrote {len(PLAN)} sections with {sum(len(z[2]) for z in PLAN)} pinned worksheets")


if __name__ == "__main__":
    main()

