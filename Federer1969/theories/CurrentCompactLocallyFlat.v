(** Federer (1969), 4.1.12, p. 368,
    supporting the required example in 4.1.31,
    p.390: a compactly supported locally flat
    current is flat. Use one original
    scalar plateau near its actual support;
    no flat index at that support is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  SmoothCompactSet SmoothTestSpaces FlatCurrentsUP CurrentContraction
  CurrentScalarCutoffs CurrentScalarSupportPlateau.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_compact_locally_flat]: the
    actual support has an original compact
    index, and its scalar plateau fixes
    the current. Local flatness gives flatness
    of that identical scalar contraction.
    See Federer 4.1.12, p. 368. *)
Theorem current_compact_locally_flat (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m) :
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@current_support R h2 n U hU m T) ->
  @is_locally_flat_current R h2 n m U hU T ->
  @is_flat_current R h2 n m U hU T.
Proof.
move=> hCompact hLocal.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose K := @Build_smooth_compact_set R X NX hNX U
  (@current_support R h2 n U hU m T) (fun x hx => hx.1) hCompact.
have [gamma [W [hW [hKW [hWU hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 n U hU K.
pose g := smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N) gamma.
have hSame := @current_scalar_support_plateau R h2 n m U hU T g W
  hW hKW hWU hOne.
have hFlat := hLocal gamma.
by rewrite -hSame in hFlat.
Qed.
