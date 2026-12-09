#!/usr/bin/env python3
"""Verify released Git blob identities, and stage executable source without edits."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

root = Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--stage', action='store_true')
p=parser.parse_args()
entries=json.loads((root/'manifest.json').read_text())
assert len({(m['ref'],m['path']) for m in entries})==len(entries)
assert all(len(m['ref'])==40 for m in entries)
target=root/'replay'
seen={}
for m in entries:
    src=root/'sources'/m['ref']/m['path']
    payload=src.read_bytes()
    blob=hashlib.sha1(f'blob {len(payload)}\0'.encode('ascii')+payload).hexdigest()
    if blob!=m['git_blob']:
        raise SystemExit(f'invalid Git blob for {src}: {blob}')
    if src.suffix=='.py' and p.stage:
        if src.name in seen and seen[src.name]!=blob:
            raise SystemExit(f'conflicting versions of {src.name}')
        seen[src.name]=blob
        target.mkdir(exist_ok=True)
        shutil.copyfile(src,target/src.name)
print(f'PASS: {len(entries)} pinned Git blobs' + (f'; staged {len(seen)} Python files' if p.stage else ''))
