import ExplicitMajority.Formula.Basic

/-!
# The cell trees of the diagram formulas

Manuscript, §8.3 "Ranks from diagrams". A cell tree is a monotone formula over the cells
`Y i j = [#{s : a_s ≥ j} ≥ i]` of the diagram of the group counts `a_s`. These are the trees
chosen by `verify_two_stop_ranks.py` (via `area_formula` in `verify_local_rank_formulas.py`): the
cheapest pivot recursion for each profile and rank, and for rank seven on four groups of eight the
manuscript's extra postfix formula (`t84_7`), which is cheaper. `t6555_5` was found for the profile
`(6, 6, 5, 5, 5, 5)`; it reads only the cells, so the order of the groups does not matter to it.

Each tree is checked in `SmallRanks.lean` against every diagram (`diagramCheck`); the comment
before a tree gives the leaf count of the resulting rank formula.
-/

namespace ExplicitMajority.CellTrees

open ExplicitMajority

/-- Cell `(i, j)`: at least `i` groups have at least `j` true inputs. -/
abbrev Y (i j : ℕ) : Formula (ℕ × ℕ) := .var (i, j)

/-- Rank 5 on four groups of four (16 inputs): the rank formula has 288 leaves. -/
def t44_5 : Formula (ℕ × ℕ) :=
  (.and (Y 2 1) (.or (.or (.or (Y 1 4) (.and (Y 3 1) (Y 1 3))) (.and (Y 2 2) (.or (Y 1 3)
    (Y 3 1)))) (.and (Y 4 1) (Y 1 2))))

/-- Rank 7 on four groups of four (16 inputs): the rank formula has 416 leaves. -/
def t44_7 : Formula (ℕ × ℕ) :=
  (.or (.and (Y 4 1) (Y 1 4)) (.and (Y 2 2) (.or (.or (.or (.and (Y 3 1) (Y 1 4)) (.and (Y 2 3)
    (.or (Y 1 4) (Y 3 1)))) (.and (Y 4 1) (Y 1 3))) (.and (Y 3 2) (.or (Y 1 3) (Y 4 1))))))

/-- Rank 3 on four groups of eight (32 inputs): the rank formula has 352 leaves. -/
def t84_3 : Formula (ℕ × ℕ) :=
  (.or (Y 1 3) (.and (Y 2 1) (.or (Y 1 2) (Y 3 1))))

/-- Rank 4 on four groups of eight (32 inputs): the rank formula has 768 leaves. -/
def t84_4 : Formula (ℕ × ℕ) :=
  (.or (Y 1 4) (.and (Y 2 1) (.or (.or (Y 1 3) (Y 2 2)) (.and (Y 3 1) (.or (Y 1 2) (Y 4 1))))))

/-- Rank 6 on four groups of eight (32 inputs): the rank formula has 1856 leaves. -/
def t84_6 : Formula (ℕ × ℕ) :=
  (.or (Y 1 6) (.and (Y 2 1) (.or (.or (Y 1 5) (.and (Y 3 1) (.or (Y 1 4) (.and (Y 4 1)
    (Y 1 3))))) (.and (Y 2 2) (.or (.or (Y 1 4) (Y 2 3)) (.and (Y 3 1) (.or (.or (Y 1 3) (Y 3 2))
    (Y 4 1))))))))

/-- Rank 7 on four groups of eight (32 inputs): the rank formula has 2336 leaves. This is the
manuscript's extra postfix formula for rank seven. -/
def t84_7 : Formula (ℕ × ℕ) :=
  (.or (.or (.or (.or (Y 1 7) (.and (Y 2 1) (Y 1 6))) (.and (.or (.and (Y 2 2) (Y 1 4)) (Y 3 1))
    (.or (Y 1 5) (Y 2 3)))) (.and (.and (Y 2 2) (Y 4 1)) (Y 1 3))) (.and (.or (.and (.and (Y 2 2)
    (Y 3 1)) (Y 1 3)) (Y 4 1)) (.or (Y 1 4) (Y 3 2))))

/-- Rank 8 on four groups of eight (32 inputs): the rank formula has 3360 leaves. -/
def t84_8 : Formula (ℕ × ℕ) :=
  (.or (Y 1 8) (.and (Y 2 1) (.or (.or (Y 1 7) (.and (Y 3 1) (.or (Y 1 6) (.and (Y 4 1)
    (Y 1 5))))) (.and (Y 2 2) (.or (.and (Y 1 3) (.or (.or (Y 1 6) (.and (Y 3 1) (.or (.or (Y 1 5)
    (.and (Y 4 1) (Y 1 4))) (.and (Y 3 2) (.or (Y 1 4) (Y 4 1)))))) (.and (Y 2 3) (.or (.or
    (Y 1 5) (Y 2 4)) (.and (Y 3 1) (.or (.or (Y 1 4) (Y 3 2)) (Y 4 1))))))) (Y 4 2))))))

/-- Rank 9 on four groups of eight (32 inputs): the rank formula has 4128 leaves. -/
def t84_9 : Formula (ℕ × ℕ) :=
  (.and (Y 2 1) (.or (.or (Y 1 8) (.and (Y 3 1) (.or (Y 1 7) (.and (Y 4 1) (Y 1 6))))) (.and
    (Y 2 2) (.or (.or (.or (Y 1 7) (.and (Y 3 1) (.or (.or (Y 1 6) (.and (Y 4 1) (Y 1 5))) (.and
    (Y 3 2) (.or (Y 1 5) (.and (Y 4 1) (Y 1 4))))))) (.and (Y 2 3) (.or (.or (.or (.or (Y 1 6)
    (.and (Y 3 1) (Y 1 5))) (.and (Y 2 4) (.or (Y 1 5) (Y 3 1)))) (.and (Y 4 1) (Y 1 4))) (.and
    (Y 3 2) (.or (.or (Y 1 4) (Y 3 3)) (Y 4 1)))))) (.and (Y 4 2) (Y 1 3))))))

/-- Rank 10 on four groups of eight (32 inputs): the rank formula has 4928 leaves. -/
def t84_10 : Formula (ℕ × ℕ) :=
  (.or (.and (Y 3 1) (.or (Y 1 8) (.and (Y 4 1) (Y 1 7)))) (.and (Y 2 2) (.or (.or (Y 1 8) (.and
    (Y 3 1) (.or (.or (Y 1 7) (.and (Y 4 1) (Y 1 6))) (.and (Y 3 2) (.or (Y 1 6) (.and (Y 4 1)
    (.or (Y 1 5) (.and (Y 4 2) (Y 1 4))))))))) (.and (Y 2 3) (.or (.or (.and (Y 1 4) (.or (.or
    (Y 1 7) (.and (Y 3 1) (.or (.or (Y 1 6) (.and (Y 4 1) (Y 1 5))) (.and (Y 3 2) (.or (Y 1 5)
    (Y 4 1)))))) (.and (Y 2 4) (.or (.or (Y 1 6) (Y 2 5)) (.and (Y 3 1) (.or (.or (Y 1 5) (Y 3 2))
    (Y 4 1))))))) (.and (Y 3 3) (.or (Y 1 4) (Y 4 1)))) (Y 4 2))))))

/-- Rank 11 on four groups of eight (32 inputs): the rank formula has 5568 leaves. -/
def t84_11 : Formula (ℕ × ℕ) :=
  (.or (.and (Y 4 1) (Y 1 8)) (.and (Y 2 2) (.or (.and (Y 3 1) (.or (.or (Y 1 8) (.and (Y 4 1)
    (Y 1 7))) (.and (Y 3 2) (.or (Y 1 7) (.and (Y 4 1) (.or (Y 1 6) (.and (Y 4 2) (Y 1 5))))))))
    (.and (Y 2 3) (.or (.or (Y 1 8) (.and (Y 3 1) (.or (.or (Y 1 7) (.and (Y 4 1) (Y 1 6))) (.and
    (Y 3 2) (.or (.or (Y 1 6) (.and (Y 4 1) (.or (Y 1 5) (.and (Y 4 2) (Y 1 4))))) (.and (Y 3 3)
    (.or (Y 1 5) (.and (Y 4 1) (.or (Y 1 4) (Y 4 2)))))))))) (.and (Y 2 4) (.or (.or (.or (.or
    (Y 1 7) (.and (Y 3 1) (Y 1 6))) (.and (Y 2 5) (.or (Y 1 6) (Y 3 1)))) (.and (Y 4 1) (Y 1 5)))
    (.and (Y 3 2) (.or (.or (Y 1 5) (Y 3 3)) (Y 4 1))))))))))

/-- Rank 12 on four groups of eight (32 inputs): the rank formula has 6464 leaves. -/
def t84_12 : Formula (ℕ × ℕ) :=
  (.and (Y 2 2) (.or (.or (.and (Y 4 1) (Y 1 8)) (.and (Y 3 2) (.or (Y 1 8) (.and (Y 4 1) (.or
    (Y 1 7) (.and (Y 4 2) (Y 1 6))))))) (.and (Y 2 3) (.or (.and (Y 1 4) (.or (.and (Y 3 1) (.or
    (.or (Y 1 8) (.and (Y 4 1) (Y 1 7))) (.and (Y 3 2) (.or (.or (Y 1 7) (.and (Y 4 1) (.or
    (Y 1 6) (.and (Y 4 2) (Y 1 5))))) (.and (Y 3 3) (.or (Y 1 6) (.and (Y 4 1) (.or (Y 1 5)
    (Y 4 2))))))))) (.and (Y 2 4) (.or (.or (.and (Y 1 5) (.or (.or (Y 1 8) (.and (Y 3 1) (.or
    (.or (Y 1 7) (.and (Y 4 1) (Y 1 6))) (.and (Y 3 2) (.or (Y 1 6) (Y 4 1)))))) (.and (Y 2 5)
    (.or (.or (Y 1 7) (Y 2 6)) (.and (Y 3 1) (.or (.or (Y 1 6) (Y 3 2)) (Y 4 1))))))) (.and
    (Y 3 3) (.or (.or (Y 1 5) (Y 3 4)) (Y 4 1)))) (Y 4 2))))) (Y 4 3)))))

/-- Rank 13 on four groups of eight (32 inputs): the rank formula has 6880 leaves. -/
def t84_13 : Formula (ℕ × ℕ) :=
  (.or (.and (Y 4 1) (.and (Y 3 2) (.or (Y 1 8) (.and (Y 4 2) (Y 1 7))))) (.and (Y 2 3) (.or (.or
    (.or (.and (Y 4 1) (Y 1 8)) (.and (Y 3 2) (.or (.or (Y 1 8) (.and (Y 4 1) (.or (Y 1 7) (.and
    (Y 4 2) (Y 1 6))))) (.and (Y 3 3) (.or (Y 1 7) (.and (Y 4 1) (.or (Y 1 6) (.and (Y 4 2)
    (Y 1 5))))))))) (.and (Y 2 4) (.or (.or (.and (Y 3 1) (.or (.or (Y 1 8) (.and (Y 4 1)
    (Y 1 7))) (.and (Y 3 2) (.or (.or (Y 1 7) (.and (Y 4 1) (.or (Y 1 6) (.and (Y 4 2) (Y 1 5)))))
    (.and (Y 3 3) (.or (Y 1 6) (.and (Y 4 1) (.or (Y 1 5) (Y 4 2))))))))) (.and (Y 2 5) (.or (.or
    (.or (.or (Y 1 8) (.and (Y 3 1) (Y 1 7))) (.and (Y 2 6) (.or (Y 1 7) (Y 3 1)))) (.and (Y 4 1)
    (Y 1 6))) (.and (Y 3 2) (.or (.or (Y 1 6) (Y 3 3)) (Y 4 1)))))) (.and (Y 3 4) (.or (Y 1 5)
    (Y 4 1)))))) (.and (Y 4 3) (Y 1 4)))))

/-- Rank 5 on the groups (6, 5, 5, 6, 5, 5) (32 inputs): the rank formula has 1124 leaves. -/
def t6555_5 : Formula (ℕ × ℕ) :=
  (.or (Y 1 5) (.and (Y 2 1) (.or (.or (.or (Y 1 4) (.and (Y 3 1) (Y 1 3))) (.and (Y 2 2) (.or
    (Y 1 3) (Y 3 1)))) (.and (Y 4 1) (.or (Y 1 2) (Y 5 1))))))

/-- Rank 3 on eight groups of eight (64 inputs): the rank formula has 896 leaves. -/
def t88_3 : Formula (ℕ × ℕ) :=
  (.or (Y 1 3) (.and (Y 2 1) (.or (Y 1 2) (Y 3 1))))

/-- Rank 4 on eight groups of eight (64 inputs): the rank formula has 2240 leaves. -/
def t88_4 : Formula (ℕ × ℕ) :=
  (.or (Y 1 4) (.and (Y 2 1) (.or (.or (Y 1 3) (Y 2 2)) (.and (Y 3 1) (.or (Y 1 2) (Y 4 1))))))

/-- Rank 5 on eight groups of eight (64 inputs): the rank formula has 3520 leaves. -/
def t88_5 : Formula (ℕ × ℕ) :=
  (.or (Y 1 5) (.and (Y 2 1) (.or (.or (.or (Y 1 4) (.and (Y 3 1) (Y 1 3))) (.and (Y 2 2) (.or
    (Y 1 3) (Y 3 1)))) (.and (Y 4 1) (.or (Y 1 2) (Y 5 1))))))

end ExplicitMajority.CellTrees
