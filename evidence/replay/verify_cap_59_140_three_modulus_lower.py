"""Cover beta in [7/6,17/14] after the early-mass and small-modulus exclusions."""
from fractions import Fraction as F
from math import floor,ceil
from multiprocessing import Pool
from verify_cap_59_140_two_modulus_box import verify_box

def cells():
    H=84
    ends=(int(H*F(7,6)),int(H*F(17,14)),floor(H*F(8,5)),ceil(H*F(79,42)))
    i0,i1,j0,j1=ends
    assert (i0,i1,j0,j1)==(98,102,134,158)
    refine={(99,j) for j in range(142,148)}|{(100,j) for j in range(134,144)}|{(101,j) for j in range(134,141)}
    direct=[];children=[]
    area=F(0)
    for i in range(i0,i1):
        for j in range(j0,j1):
            if (i,j) in refine:
                for u in (2*i,2*i+1):
                    for v in (2*j,2*j+1):
                        children.append((F(u,2*H),F(u+1,2*H),F(v,2*H),F(v+1,2*H),2*H))
                        area+=F(1,4*H*H)
            else:
                direct.append((F(i,H),F(i+1,H),F(j,H),F(j+1,H),H))
                area+=F(1,H*H)
    assert area==F((i1-i0)*(j1-j0),H*H)
    assert (len(direct),len(children))==(73,92)
    return direct,children

if __name__=="__main__":
    with Pool(2) as pool:
        for B in cells():
            result=pool.starmap(verify_box,B)
            for cell,(v,n) in zip(B,result):
                assert v is not None and v<=1,(cell,v,n)
            print("PASS",len(B),"exact boxes at H",B[0][-1],"max",max(v for v,_ in result),flush=True)
