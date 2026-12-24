"""Independent integer coverage check, no external files needed."""
W,H=259,261
tiles=[(0,0,131),(130,131,1),(130,132,129),(0,131,130),
       (131,0,72),(131,72,60),(191,72,28),(191,100,32),
       (203,0,56),(203,56,16),(219,56,40),(219,96,4),(223,96,36)]
assert len({s for x,y,s in tiles})==len(tiles)
assert sorted(s for x,y,s in tiles if s%2)==[1,129,131]
assert sum(s*s for x,y,s in tiles)==W*H
cells=bytearray(W*H)
for x,y,s in tiles:
    assert 0<s and 0<=x<=W-s and 0<=y<=H-s
    for j in range(y,y+s):
        for i in range(x,x+s):
            cells[i+W*j]+=1
assert min(cells)==max(cells)==1
print(W,H,len(tiles),len(cells),sorted(s for x,y,s in tiles),min(cells),max(cells))
