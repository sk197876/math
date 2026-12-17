(** Federer (1969), 4.3.19, p. 460. In the actual paired real
    coordinates of 3.4.12, p. 339, the tangent-vector condition
    is unchanged and the real analytic depth is at most twice
    the holomorphic depth. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed ComplexNormUP
  FiniteCoordinates FiniteDualDimension StandardHermitian StandardHermitianCoordinates
  ComplexEuclideanCoordinates ComplexEuclideanCoordinateTopology HolomorphicCoordinateNorm
  RealNormUP NormMetric InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  TangentConeUP SetGermUP SetGermCentreMember SetGermOrder
  AnalyticSetLocalDepth AnalyticIdealDepthMonotonicity
  HolomorphicSetLocalDepth HolomorphicGermVanishingSealed HolomorphicDepthSealed
  HolomorphicVarietyGermUP HolomorphicChainSupportDepth HolomorphicRealGermDepthUpper.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicTangentRealCoordinates.
Variable R : realType.
Variable n : nat.
Local Notation c := (ComplexScalars.C R).
Local Notation X := (coordinate_space c n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) X).
Local Notation Y := (R_n R (n+n)).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R (n+n))).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation u := (hom_as_linear (@complex_from_real_coordinate_hom R n)).
Local Notation v := (hom_as_linear (@complex_real_coordinate_hom R n)).
Local Notation CTan := (@norm_tangent_cone R XR NC).
Local Notation YTan := (@norm_tangent_cone R Y NY).

(** Source for [holomorphic_tangent_from_real_coordinates]: the
    tangent inclusion in Federer 4.3.19, p. 460, uses the
    original norm tangent condition of 3.1.21, p. 233. *)
Lemma holomorphic_tangent_from_real_coordinates (S : set X) (a w : Y) :
  YTan (u @^-1` S) a w -> CTan S (u a) (u w).
Proof.
move=> hw eps he.
have [x [r [hx [hr [hX hW]]]]] := hw eps he.
exists (u x), r; repeat split=> //.
- rewrite -linearB.
  change (is_true (NC (@complex_from_real_coordinates R n (x-a)) < eps)).
  by rewrite complex_inverse_euclidean_coordinate_norm.
- rewrite -linearB -linearZ -linearB.
  change (is_true (NC (@complex_from_real_coordinates R n (r*:(x-a)-w)) < eps)).
  by rewrite complex_inverse_euclidean_coordinate_norm.
Qed.

(** Source for [holomorphic_support_real_depth_bound]: the real
    dimension estimate used for the analytic ball cut in Federer
    4.3.19, p. 460. The complex hull has the same ideal as the
    set germ, and 3.4.12, p. 339 bounds its paired real dimension. *)
Lemma holomorphic_support_real_depth_bound (S : set X) a m :
  S a -> (@holomorphic_set_local_depth R n S a <= m)%N ->
  (@analytic_set_local_depth R (n+n) (u @^-1` S) (v a) <= m+m)%N.
Proof.
move=> ha hD.
pose S0 := [set x : X | S (a+x)].
pose Z := [set y : Y | (u @^-1` S) (v a+y)].
have eZ : Z = u @^-1` S0.
  apply: funext=> y.
  change (S (u (v a+y)) = S (a+u y)).
  have eA : u (v a) = a := @complex_real_coordinatesK R n a.
  by rewrite linearD eA.
have [hI [hVar [hSub eI]]] := @holomorphic_chain_variety_hull R n (@set_germ CT 0 S0).
have [W [H [hW [hH eH]]]] := hVar.
rewrite -eH in hSub eI.
have hHV : @is_holomorphic_variety_germ R X NC hNC 0 (@set_germ CT 0 H) by exists W,H.
have [O [hO [h0 hIn]]] := (@set_germ_subset_original CT 0 S0 H).1 hSub.
have hH0 : H 0.
  apply: hIn h0; change (S (a+0)); by rewrite addr0.
have hH0g := @set_germ_centre_member_nonempty CT 0 H hH0.
have hReal := @holomorphic_real_germ_depth_upper R n H hHV hH0g.
rewrite eI in hReal.
pose P := u @^-1` O.
have hP : @open YT P.
  exact: ((@continuousP YT CT u).1 (@complex_from_real_coordinate_hom_continuous R n) O hO).
have hP0 : P 0 by change (O (u 0)); rewrite linear0.
have hIncl : set_germ_subset (@set_germ YT 0 (u @^-1` S0)) (@set_germ YT 0 (u @^-1` H)).
  apply/set_germ_subset_original; exists P; split=> //; split=> //.
  by move=> y hy hY; exact: (hIn (u y) hy hY).
have hMono := @analytic_variety_ideal_depth_monotone R Y
  (@euclidean_inner_product R (n+n)) (@euclidean_inner_productP R (n+n))
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n))
  (dual_basis (@coordinate_basisP R (n+n))) _ _ hIncl.
rewrite /analytic_set_local_depth -/Z eZ.
exact: (leq_trans hMono (leq_trans hReal (leq_add hD hD))).
Qed.
End HolomorphicTangentRealCoordinates.
