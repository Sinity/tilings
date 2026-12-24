"""Exact check of a dissection of a W x H board into rectangles (x,y,w,h): inside, no overlap, full area."""
def check_board(W, H, B):
    assert all(x >= 0 and y >= 0 and w > 0 and h > 0 and x + w <= W and y + h <= H for x, y, w, h in B)
    for i, (x, y, w, h) in enumerate(B):
        for X, Y, U, V in B[:i]: assert x + w <= X or X + U <= x or y + h <= Y or Y + V <= y
    assert sum(w * h for *_, w, h in B) == W * H
