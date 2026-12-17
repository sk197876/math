(** Federer (1969), 4.3.14, p. 452: one compact rectifiable
    representative suffices near the compact annulus of a positive
    interval of radii. Build it from the local germs of 4.1.24, p. 381. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology constructive_ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentWholeSupportClosed CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions IntegralCurrentUnionGroups
  TopologicalGroupUP NormalTopCoefficient NuRepresentativePlaneRestriction
  FlatChainsModNuSlice CurrentSlicesUP MetricClosedBalls CompactFiniteCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeCompactGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation U := (@setT X).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation CB := (@metric_closed_ball R XT).
Local Notation OB x r := [set y : XT | mdist x y < r].

(** Federer (1969), 4.1.24, pp. 380–381, the rectifiable group and
    its locally determined version, with the measurable restriction of
    4.1.7, pp. 355–356, and the rectifiable restriction of 4.1.28(5),
    p. 385. A finite subcover of open balls comes from 2.2.5, p. 63. *)
Lemma current_locally_rectifiable_compact_agreement_top (T : C) (K : set XT) :
  @is_locally_rectifiable_current R h2 n U hU m T -> compact K ->
  exists Q : C, Rect Q /\ K `<=` ~` spt (T-Q).
Proof.
move=> hTR hK.
have hPatch (x : XT) : exists p : C * R, Rect p.1 /\
    0<p.2 /\ CB x p.2 `<=` ~` spt (T-p.1).
  have [S [hS hx]] := @hTR x Logic.I.
  have hO := closed_openC (@current_whole_support_closed R h2 n m hU (T-S)).
  have hNb : nbhs x (~` spt (T-S)) by move: hO; rewrite openE=> h; exact: h x hx.
  have [d hd hB] := (metricType_numDomainType.nbhs_mdistP x _).1 hNb.
  have hTwo : 0 < (2:R) by rewrite ltr0n.
  exists (S,d/2); split; first exact hS.
  split; first exact: (divr_gt0 hd hTwo).
  move=> y hy; apply: hB.
  have hHalf : (d/2 < d)%R by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  exact: (le_lt_trans hy hHalf).
have [P hP] := choice hPatch.
pose W (x : XT) := OB x (P x).2.
pose H (x : XT) := CB x (P x).2.
have hW x : @open XT (W x) := metric_open_ball_open x (P x).2.
have hH x : @closed XT (H x) := @metric_closed_ball_closed R XT x (P x).2.
have hC : K `<=` \bigcup_(x in [set: XT]) W x.
  move=> x hx; exists x=> //.
  by rewrite /W /= mdistxx; exact: (hP x).2.1.
have [F _ hCov] := @compact_open_finite_cover XT XT setT W K hK
  (fun x _ => hW x) hC.
have hGroup := @rectifiable_current_union_subgroup R h2 n m U hU.
have hSum (l : seq XT) : exists S : C,
    Rect S /\ forall x, (exists j, j \in l /\ W j x) -> ~ spt (T-S) x.
  elim: l=> [|j l [S [hS hOld]]].
  - exists 0; split; first exact: subgroup_unit hGroup.
    by move=> x [i [hi _]].
  pose V := (P j).1.
  pose D := V-S.
  have hD : Rect D := @nu_flat_global_rect_sub R h2 n U hU m V S (hP j).1 hS.
  have hRep := current_finite_mass_representation
    (rectifiable_current_is_flat_finite_mass hD).2.
  pose A := @nu_closed_restriction R h2 n m D hRep (H j) (hH j).
  have hA : Rect A := @nu_closed_restriction_rectifiable R h2 n m D hRep (H j) (hH j) hD.
  have hSupport : spt A `<=` spt D.
    rewrite /A /nu_closed_restriction.
    exact: current_measurable_restriction_support_subset.
  have hCarrier : spt A `<=` H j :=
    @nu_closed_restriction_support R h2 n m D hRep (H j) (hH j).
  have hOff : H j `<=` ~` spt (T - V) := (hP j).2.2.
  have hWoff : W j `<=` ~` spt (T - V).
    move=> x hx; apply: hOff.
    change (is_true (mdist j x <= (P j).2)).
    exact: ltW hx.
  have hRemain : spt (D-A) `<=` ~` W j.
    apply: (@nu_closed_restriction_remainder_support R h2 n m D hRep (H j)
      (hH j) (~` W j) (open_closedC (hW j))).
    move=> x _; case: (pselect (W j x))=> hh.
    - left; change (is_true (mdist j x <= (P j).2)).
      exact: ltW hh.
    by right.
  exists (S+A); split.
  - exact (@subgroup_mul C (fun E F : C => E+F) (fun E : C => -E) 0 Rect hGroup S A hS hA).
  move=> x [i [hi hx]]; move: hi; rewrite in_cons=> /orP [/eqP e|hi].
  - subst i.
    have hEq : T - (S+A) = (T-V) + (D-A).
      by rewrite /D opprD !addrA subrK.
    rewrite hEq=> hSupp.
    have hUnion := @current_support_linear_union R h2 n m U hU 1 (T-V) (D-A).
    rewrite scale1r in hUnion; have [hLeft|hRight] := hUnion x hSupp.
    + exact: (hWoff x hx hLeft).
    exact: (hRemain x hRight hx).
  have hNoOld := hOld x (ex_intro _ i (conj hi hx)).
  have hNoA : ~ spt A x.
    move=> hxA; have hNoV := hOff x (hCarrier x hxA).
    have hEq : D = -(T-V)+(T-S) by rewrite /D opprB addrA subrK.
    have hUnion := @current_support_linear_union R h2 n m U hU (-1) (T-V) (T-S).
    rewrite scaleN1r -hEq in hUnion.
    have [hLeft|hRight] := hUnion x (hSupport x hxA).
    + exact: hNoV hLeft.
    exact: hNoOld hRight.
  have hUnion := @current_support_linear_union R h2 n m U hU (-1) A (T-S).
  rewrite scaleN1r [(-A)+(T-S)]addrC -addrA -opprD in hUnion.
  move=> hSupp; have [hLeft|hRight] := hUnion x hSupp.
  - exact: hNoA hLeft.
  exact: hNoOld hRight.
have [S [hS hOff]] := hSum (enum_fset F).
exists S; split=> // x hx; apply: hOff.
have [j hj hxW] := hCov x hx.
exists j; split; last exact hxW.
exact hj.
Qed.
End CurrentConeCompactGerm.

Lemma current_locally_rectifiable_compact_agreement (R : realType)
    (h2 : (1+1:R)!=0) n m
    (hU : forall x : R_n R n, setT x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) setT x)
    (T : @current_space R h2 n setT hU m)
    (K : set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))) :
  @is_locally_rectifiable_current R h2 n setT hU m T -> compact K ->
  exists Q : @current_space R h2 n setT hU m,
    @is_rectifiable_current R h2 n setT hU m Q /\
    K `<=` ~` (@current_support R h2 n setT hU m (T-Q)).
Proof.
have e : hU = @normal_top_base_interior R n := Prop_irrelevance _ _.
subst hU.
exact: (@current_locally_rectifiable_compact_agreement_top R h2 n m T K).
Qed.
