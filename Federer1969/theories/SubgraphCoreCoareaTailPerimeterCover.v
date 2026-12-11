(** Federer (1969), 4.5.9 (3), p. 494. Use the actual 4.5.4
    covering theorem on the small-perimeter height superlevels. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import SubgraphCorePerimeterFivefold
  SubgraphCorePerimeterCover SubgraphCoreCoareaTailNull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_coarea_tail_perimeter_cover]: the
    application of 4.5.4, p. 477, in the proof of Federer 4.5.9 (3),
    p. 494, with the original positive covering coefficient. *)
Lemma subgraph_core_coarea_tail_perimeter_cover (R : realType)
    (h2 : (1 + 1 : R) != 0) k :
  exists c, @subgraph_core_coarea_tail_perimeter_cover_law R h2 k c.
Proof.
exists (@subgraph_core_perimeter_fivefold_constant R k); split.
- exact: (@subgraph_core_perimeter_fivefold_constant_positive R k).
exact: (@federer_4_5_4 R h2 k).
Qed.
