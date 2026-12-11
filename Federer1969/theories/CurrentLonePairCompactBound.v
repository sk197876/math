(** Federer (1969), 4.1.29, p. 387, separability assertion:
    each original L1 pair has a compact flat index on which
    its actual image is bounded by J. This is the existential
    form of the first proposition in 4.1.18, p. 375, used
    before applying a neighbourhood retraction. No mass or
    normality of the image is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces FlatCurrentsUP CurrentFlatNorm
  CompactSummableMultivectorAmbient CurrentCompactClosedTubeInside
  CurrentLonePairImageUP CurrentLonePairImageSealed CurrentLonePairCost
  CurrentLonePairFlatMembership.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_lone_pair_compact_bound]:
    a suitable compact index and the sharp F<=J bound exist
    simultaneously, supporting 4.1.29, p. 387. The index is
    derived from the literal compact field supports and a positive
    closed tube inside U. It is not inferred merely from spt q. *)
Theorem current_lone_pair_compact_bound (R : realType)
    (h2 : (1+1:R)!=0) n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (v : @current_lone_pair_space R h2 n m U hU) :
  exists K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U,
    @is_flat_current_supported_in R h2 n m U hU K
      (@CurrentLonePair.map R h2 n m U hU v) /\
    (@current_flat_norm R h2 n m U hU K (@CurrentLonePair.map R h2 n m U hU v)<=
      (@current_lone_pair_cost R h2 n m U hU v)%:E)%E.
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose A := @compact_summable_multivector_ambient_support R h2 n m U hU v.1.
pose B := @compact_summable_multivector_ambient_support R h2 n m.+1 U hU v.2.
have hA := @compact_summable_multivector_ambient_support_laws R h2 n m U hU v.1.
have hB := @compact_summable_multivector_ambient_support_laws R h2 n m.+1 U hU v.2.
have hInside : (A `|` B) `<=` U.
  move=> x [hx|hx]; [exact: hA.2.1 x hx | exact: hB.2.1 x hx].
pose K0 := @Build_smooth_compact_set R X NX hNX U (A `|` B) hInside
  (compactU hA.1 hB.1).
have [delta [hDelta hTube]] := @current_compact_closed_tube_inside_exists R n U hU K0.
have hBound := @current_lone_pair_flat_membership R h2 n m U hU v delta hDelta hTube.
cbn zeta in hBound.
eexists; exact: hBound.
Qed.
