(** Federer (1969), 4.1.31(2), p. 390:
    the nonnegative local multiplicities and
    unit fields agree on overlaps.
    Connectedness makes a positive multiplicity
    constant and gives one continuous
    union of the local unit fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric
  ConnectedOpenCoverConstants CompatibleOpenFieldGluing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [positive_unit_field_patch_gluing]: the
    connected patching of (Q,p,eta) in
    4.1.31(2), p. 390. Empty
    patches impose no multiplicity constraint;
    one positive patch is selected only
    inside the existence proof. The
    original overlap equations are retained. *)
Theorem positive_unit_field_patch_gluing (R : realType)
    (X : topologicalType) (V : lmodType R) (N : V -> R)
    (hN : is_real_norm N) (I : Type) (Q : I -> set X)
    (p : I -> R)
    (eta : forall i, set_type (Q i) -> real_norm_metric_space hN) :
  connected (@setT X) ->
  (forall i, open (Q i)) -> (forall x, exists i, Q i x) ->
  (forall i, 0 <= p i) -> (forall i, continuous (eta i)) ->
  (forall i b, N (eta i b) = 1) ->
  (forall i j (a : set_type (Q i)) (b : set_type (Q j)),
    set_val a = set_val b -> p i *: eta i a = p j *: eta j b) ->
  (exists i, exists a, Q i a /\ 0 < p i) ->
  exists r : R, exists zeta : X -> real_norm_metric_space hN,
    0 < r /\ continuous zeta /\ (forall x, N (zeta x) = 1) /\
    forall i (b : set_type (Q i)), p i = r /\ zeta (set_val b) = eta i b.
Proof.
move=> hConnected hOpen hCover hNonnegative hContinuous hUnit hWeighted
  [i0 [a0 [hA0 hPositive]]].
have hOverlap i j x (hI : Q i x) (hJ : Q j x) : p i = p j.
  pose ai : set_type (Q i) := exist _ x (mem_set hI).
  pose bj : set_type (Q j) := exist _ x (mem_set hJ).
  have hNorm := congr1 N (hWeighted i j ai bj (erefl x)).
  by rewrite !(real_seminorm_scale hN.1) !hUnit !mulr1
    (ger0_norm (hNonnegative i)) (ger0_norm (hNonnegative j)) in hNorm.
have hLabels := @connected_open_cover_constants X I R Q p
  hConnected hOpen hCover hOverlap.
pose r := p i0.
have hP i (b : set_type (Q i)) : p i = r.
  symmetry; exact: hLabels a0 (set_val b) i0 i hA0 (set_valP b).
have hR : r != 0 := lt0r_neq0 hPositive.
have hFields i j (a : set_type (Q i)) (b : set_type (Q j))
    (hSame : set_val a = set_val b) : eta i a = eta j b.
  apply: (scalerI hR).
  have h := hWeighted i j a b hSame.
  by rewrite (hP i a) (hP j b) in h.
have [zeta [hZeta hAgree]] := @compatible_open_field_gluing
  X (real_norm_metric_space hN) I Q eta hOpen hCover hContinuous hFields.
have hZetaUnit x : N (zeta x) = 1.
  have [i hI] := hCover x.
  pose b : set_type (Q i) := exist _ x (mem_set hI).
  rewrite (hAgree i b); exact: hUnit i b.
exists r,zeta; split; first exact hPositive.
split; first exact hZeta.
split; first exact hZetaUnit.
move=> i b; split; [exact: hP i b | exact: hAgree i b].
Qed.
