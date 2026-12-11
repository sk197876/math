(** Allard (1972), end of the proof of 6.3, p. 458.
    Pass the projected mass bound to the weak limit and
    cancel the positive volume of the plane disk. The
    smallest positive integer greater than d then identifies
    the integer multiplicity of the limiting plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype sequences.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardWeakConvergence AllardBesicovitchMeasures AllardVarifoldTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessIntegerLimit.
Variables (R : realType) (n k : nat).
Local Notation GB := (grassmann_bundle R n k).
Variables (W_ : nat -> set GB -> \bar R) (W : set GB -> \bar R).

Theorem allard_6_3_projected_mass_integer (d volume : R) (nu i0 : nat) :
  0 < d -> 0 < volume -> (nu.-1%:R : R) <= d -> d < (nu%:R : R) ->
  (forall i, is_varifold (W_ i)) -> is_varifold W ->
  (W_ : nat -> allard_weak_space R GB) @ \oo --> (W : allard_weak_space R GB) ->
  W setT = (d*volume)%:E ->
  (forall i, (i0 <= i)%N -> (W_ i setT <= (nu.-1%:R*volume)%:E)%E) ->
  d = (nu.-1%:R : R) /\ (0 < nu.-1)%N.
Proof.
move=> d0 volume0 lower upper is_W_ is_W weak mass bound.
have [D [count_D dense_D]] := @grassmann_bundle_separable R n k.
have [weak_open _] := (allard_2_6_2_c count_D dense_D
  (@grassmann_bundle_locally_compact R n k) (fun i => varifold_allard_radon (is_W_ i))
  (varifold_allard_radon is_W)).1 weak.
have limit_upper := le_trans (weak_open setT openT)
  (@limn_einf_le_frequently R (fun i => W_ i setT) (nu.-1%:R*volume)%:E
    (fun N => ex_intro2 _ _ (maxn N i0) (leq_maxl N i0) (bound _ (leq_maxr N i0)))).
have upper' : d <= (nu.-1%:R : R).
  by move: limit_upper; rewrite mass lee_fin ler_pM2r.
have equal : d = (nu.-1%:R : R) by apply/le_anti/andP; split.
by split=> //; move: d0; rewrite equal ltr0n.
Qed.

End CompactnessIntegerLimit.
