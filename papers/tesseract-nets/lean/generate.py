"""Emit literal rows and untrusted spanning orders for Lean to check."""
from pathlib import Path
from hashlib import sha256

raw = (Path(__file__).resolve().parents[1] / "nets.txt").read_bytes()
assert sha256(raw).hexdigest() == "198b8e0aade45d965b31082980ce5d87d184523d45cc6a5ca3e997bc70852de8"
rows = [[tuple(map(int, p.split(","))) for p in line.split()] for line in raw.decode().splitlines()]
assert len(rows) == 261 and all(len(row) == 8 for row in rows)


def witness(row):
    seen, rest = row[:1], row[1:]
    while rest:
        p = next(p for p in rest if any(sum(abs(a-b) for a,b in zip(p,q)) == 1 for q in seen))
        rest.remove(p)
        seen.append(p)
    return seen[::-1]


print("""import Certificate

-- Generated from nets.txt by generate.py. Coordinates retain file order.
namespace TesseractNets
set_option maxHeartbeats 2000000
""")
for i in range(87):
    a,b,c = rows[3*i:3*i+3]
    print(f"""def block{i} : Triple :=
  ({a},
   {b},
   {c})

theorem checked{i} : Checked block{i} := by
  refine ⟨⟨?_, by decide +kernel⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩""")
    for row in [a+b+c, a, b, c]:
        print(f"  · exact certified _ {witness(row)} (by decide +kernel) (by decide +kernel)")
    print()

print("def blocks : List Triple := [" + ",\n  ".join(f"block{i}" for i in range(87)) + "]")
print("""
theorem blocks_length : blocks.length = 87 := rfl
theorem blocks_checked : ∀ t ∈ blocks, Checked t := by
  unfold blocks""")
for i in range(87):
    print(f"  refine List.forall_mem_cons.mpr ⟨checked{i}, ?_⟩")
print("  simp\n\nend TesseractNets")
