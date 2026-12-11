(** Federer (1969), 4.1.28, pp. 384–385:
    condition (2) implies condition (1).
    Choose a compact neighbourhood of the
    actual compact support inside the original
    open U, using the earlier compact
    exhaustion. Its fixed-index rectifiability is
    one witness for the original compact
    union. No flatness or mass premise
    is needed for this implication. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct SmoothCompactSet SmoothCompactNeighbourhoods
  CurrentSpaces FunctionalSupportUP IntegralCurrentClassesUP
  RectifiableCurrentCharacterisationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section InteriorIndex.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation support := (@current_support R h2 n U hU m).

(** Source for [current_compact_support_interior_index]:
    the compact neighbourhood used in the
    proof that (2) implies (1),
    4.1.28, p. 385. Reuse the
    existing compact-neighbourhood theorem of 4.1.14,
    p. 370. Empty support and empty
    U require no point choice. *)
Theorem current_compact_support_interior_index (T : C) :
  @compact (real_norm_metric_space hNX) (support T) ->
  exists K : smooth_compact_set hNX U,
    forall x, support T x ->
      norm_domain_interior NX (smooth_compact_carrier K) x.
Proof.
move=> hCompact.
have hInside : support T `<=` U by move=> x hx; exact: hx.1.
pose J := @Build_smooth_compact_set R X NX hNX U (support T) hInside hCompact.
exact: (@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU J).
Qed.

(** Source for [rectifiable_every_interior_index]: the original
    implication (2) to (1) in
    4.1.28, p. 385. The original
    compact-support hypothesis gives the needed index;
    condition (2) supplies its rectifiability. *)
Theorem rectifiable_every_interior_index (T : C) :
  @compact (real_norm_metric_space hNX) (support T) ->
  @is_every_interior_index_rectifiable_current R h2 n m U hU T ->
  @is_rectifiable_current R h2 n U hU m T.
Proof.
move=> hCompact hEvery.
have [K hInterior] := current_compact_support_interior_index hCompact.
exists K; exact: hEvery K hInterior.
Qed.
End InteriorIndex.
