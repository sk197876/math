(** Federer (1969), 4.3.19, p. 460. The finite homogeneous
    majorant of 3.4.11, p. 338 bounds the complex hull depth
    at every point of the support of the tangent current. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology.
From Federer Require Import ComplexScalarSealed ScalarRestriction ComplexNormUP
  FiniteCoordinates RealNormUP NormMetric
  NormDifferentialUP NormBoundedLinearTopology
  TangentConeUP SetGermUP SetGermSealed SetGermOrder SetGermExistence
  HolomorphicVarietyGermUP HolomorphicCoordinateNorm HolomorphicGermVanishingSealed
  HolomorphicSetLocalDepth HolomorphicSetDimension BoundedNaturalSupremumUP
  HolomorphicChainSupportDepth HolomorphicFiniteHomogeneousMajorant
  FiniteZeroSetSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicTangentSupportMajorant.
Variable R : realType.
Variable n : nat.
Local Notation X := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) X).
Local Notation N := (@holomorphic_coordinate_norm R n).
Local Notation hN := (complex_norm_real (@holomorphic_coordinate_norm_laws R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation germ := (@set_germ XT 0).
Local Notation V := (@is_holomorphic_variety_germ R X N hN 0).
Local Notation Tan := (@norm_tangent_cone R XR N).
Local Notation dim := (@holomorphic_set_local_depth R n).

(** Source for [holomorphic_tangent_from_germ_inclusion]: the
    tangent cone of 3.1.21, p. 233 depends only on a neighbourhood
    of the centre, as used in Federer 4.3.19, p. 460. *)
Local Lemma holomorphic_tangent_from_germ_inclusion (S H : set X) (a : X) :
  set_germ_subset (germ [set x | S (a+x)]) (germ H) -> Tan S a `<=` Tan H 0.
Proof.
move=> /(@set_germ_subset_original XT 0) [O [hO [h0 hIn]]] v hv eps he.
have hNbh : @norm_domain_interior R XR (fun x : XR => N x) O (0 : XR).
  apply: (@norm_domain_interior_neighbourhood R XR N hN O 0).2.
  exact: open_nbhs_nbhs (conj hO h0).
have [s [hs hBall]] := hNbh.
have [x [r [hx [hr [hX hV]]]]] := hv (Num.min s eps) (ltac:(by rewrite lt_min hs he)).
move: hX hV; rewrite !lt_min=> /andP [hsx hex] /andP [_ hev].
exists (x-a), r; split.
  apply: (hIn (x-a)); first by change (S (a+(x-a))); rewrite addrC subrK.
  by move: (hBall (x-a) hsx); rewrite add0r.
by rewrite subr0; split=> //; split.
Qed.

(** Source for [holomorphic_tangent_support_depth]: the
    holomorphic hull of the tangent support in Federer 4.3.19,
    p. 460 has dimension at most that of the original hull.
    The global homogeneous majorant is the last assertion of
    Federer 3.4.11, p. 338. *)
Theorem holomorphic_tangent_support_depth (S D : set X) (a : X) (m : nat) :
  S a -> (dim S a <= m)%N -> D `<=` Tan S a ->
  forall b, D b -> (dim D b <= m)%N.
Proof.
move=> ha hm hTan b hb.
pose S0 := [set x : X | S (a+x)].
have [hI [hV [hSub eI]]] := @holomorphic_chain_variety_hull R n (germ S0).
have [U [H [hU [hH eH]]]] := hV.
rewrite -eH in hSub eI.
have hH' : V (germ H) by exists U,H.
have hH0 : H 0.
  have [O [_ [h0 hO]]] := (@set_germ_subset_original XT 0 S0 H).1 hSub.
  apply: hO h0; by change (S (a+0)); rewrite addr0.
have hNonempty : germ H <> germ set0.
  move/set_germ_equality_original=> [O [_ [h0 hO]]].
  have h := conj hH0 h0 : (H `&` O) 0.
  by rewrite hO in h; case: h.
have [J [k [P [_ [hMajor hDim]]]]] :=
  @holomorphic_finite_homogeneous_majorant_exists R n H hH' hNonempty.
pose L := @FiniteZeroSet.value [the zmodType of (ComplexScalars.C R)^o] X setT J P.
have hDL : D `<=` L := subset_trans hTan
  (subset_trans (@holomorphic_tangent_from_germ_inclusion S H a hSub) hMajor).
have hDb := @holomorphic_chain_local_depth_mono R n D L b hDL.
have hLb := (bounded_natural_supremum_upper (@holomorphic_set_dimension_laws R n L))
  b (@hDL b hb).
apply: leq_trans (leq_trans hDb hLb) _.
apply: leq_trans hDim _.
by rewrite eI.
Qed.
End HolomorphicTangentSupportMajorant.
