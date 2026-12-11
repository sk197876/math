(** Federer (1969), 4.1.31(2), p. 390, and 4.2.26, p. 432.
    The component patch cover uses local balanced representatives.
    Odd uniqueness makes their ordinary germs agree on overlaps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  Hom CurrentSpaces CurrentSupportGeometry CurrentCoefficientNorms
  CurrentSupportAgreement
  CurrentSupportExtensionality CurrentBoundary EuclideanSubmanifoldUP
  SubmanifoldConstancyPatchUP SubmanifoldComponentConstancyUP
  SubmanifoldComponentPatchTopology SubmanifoldComponentPatchField
  SubmanifoldVanishingCurrentPatch IntegralCurrentClassesUP
  FlatChainsModNuCongruence
  NuRepresentativeDefinition NuSubmanifoldLocalSupport NuSubmanifoldLocalLift
  NuSubmanifoldOpenPatch NuSubmanifoldPatchOverlap NuSubmanifoldOddLocal
  NormalTopCoefficient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldComponentPatches.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := j.+1.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation F d := (@setT (X d)).
Local Notation hF d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C d h := (@current_space R h2 d (F d) h m).
Local Notation Bal d h := (@nu_representative R h2 d (F d) h nu m).
Local Notation Cong d h := (@nu_congruent R h2 d (F d) h nu m).
Local Notation bd d h := (@current_boundary R h2 d j (F d) h).
Local Notation spt d h p := (@current_support R h2 d (F d) h p).
Local Notation sptNu d h p := (@nu_support R h2 d (F d) h nu p).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set (XT n).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX n) U x.
Variable T : @current_space R h2 n U hU m.
Variable B : set (XT n).
Variable b : X n.
Local Notation D := (@connected_component (XT n) B b).
Local Notation DT := [the topologicalType of set_type (D : set (XT n))].
Local Notation LocalSupport p :=
  (@nu_local_integral_flat_support R h2 n nu U hU p).
Local Notation LocalLift := (@nu_submanifold_local_lift R h2 n nu m U hU T).
Local Notation Patch S :=
  (@submanifold_component_patch R h2 n j (F n) (hF n) B D S).
Local Notation car S :=
  (@component_patch_carrier R h2 n j (F n) (hF n) B D S).

(** Source for [nu_submanifold_component_patch]:
    The original class of triples on p. 390 with their actual
    local balanced representatives for the extension on p. 432. *)
Record nu_submanifold_component_patch : Type := {
  nu_component_patch_lift : C n (hF n);
  nu_component_patch_balanced : Bal n (hF n) nu_component_patch_lift;
  nu_component_patch_inside : spt n (hF n) m nu_component_patch_lift `<=` U;
  nu_component_patch_triple : Patch nu_component_patch_lift;
  nu_component_patch_agreement : forall x,
    car nu_component_patch_lift nu_component_patch_triple x ->
    LocalLift nu_component_patch_lift x
}.
Local Notation I := nu_submanifold_component_patch.
Local Notation Lift := nu_component_patch_lift.
Local Notation triple := nu_component_patch_triple.
Local Notation Q i := (car (Lift i) (triple i)).
Local Notation coeff i :=
  (@component_patch_coefficient R h2 n j (F n) (hF n) B D (Lift i) (triple i)).
Local Notation P i := (@component_patch_on_component R h2 n j (F n) (hF n)
  B b (Lift i) (triple i)).
Local Notation theta i := (@component_patch_relative_field R h2 n j
  (F n) (hF n) B b (Lift i) (triple i)).
Local Notation laws i := (@component_patch_laws R h2 n j (F n) (hF n)
  B D (Lift i) (triple i)).

(** Source for [nu_submanifold_component_patch_cover]:
    Every point of the original component belongs to a certified
    local patch, as on p. 390, with no global mass assumption. *)
Lemma nu_submanifold_component_patch_cover :
  (forall (S : C m (hF m)) (x : X m),
    Bal m (hF m) S -> ~ sptNu m (hF m) j (bd m (hF m) S) x ->
    ~ spt m (hF m) j (bd m (hF m) S) x) ->
  (0 < nu)%N -> B `<=` U -> @is_euclidean_submanifold R n m 1%N B ->
  @is_locally_integral_flat_current R h2 n U hU m T ->
  @closed (subspace U) (LocalSupport m T `\` B) ->
  LocalSupport j (@current_boundary R h2 n j U hU T) `<=` U `\` B ->
  forall c : DT, exists i : I, P i c.
Proof.
move=> hTop hNu hBU hB hL hE hBd c.
have hBc := @connected_component_sub (XT n) B b _ (set_valP c).
have [S [A [p [eta [hSB [hSU [hSA hPatch]]]]]]] :=
  @nu_submanifold_open_balanced_patch_exists R h2 n j nu hTop U hU T B
    hBU hB hL hE hBd (set_val c) hBc hNu.
pose i := @Build_submanifold_component_patch R h2 n j (F n) (hF n) B D S
  c A p eta hPatch.
exists (@Build_nu_submanifold_component_patch S hSB hSU i hSA).
exact: submanifold_constancy_patch_point hPatch.
Qed.

(** Source for [nu_submanifold_component_patch_weighted_agreement]:
    Weighted fields match on intersecting patches, because odd
    uniqueness on p. 432 makes the local representatives agree. *)
Lemma nu_submanifold_component_patch_weighted_agreement :
  (forall S1 S2 : C n (hF n),
    Bal n (hF n) S1 -> Bal n (hF n) S2 -> Cong n (hF n) S1 S2 -> S1 = S2) ->
  (0 < nu)%N -> @is_euclidean_submanifold R n m 1%N B ->
  forall (i k : I) (ci : set_type (P i)) (ck : set_type (P k)),
    set_val ci = set_val ck -> coeff i *: theta i ci = coeff k *: theta k ck.
Proof.
move=> hUnique hNu hB i k ci ck e.
pose x := set_val (set_val ci).
have hxi : Q i x := set_valP ci.
have hxk : Q k x by rewrite /x e; exact: set_valP ck.
have hM := @nu_submanifold_local_lift_overlap R h2 n nu m U hU T
  (Lift i) (Lift k) x (@nu_component_patch_agreement i x hxi)
  (@nu_component_patch_agreement k x hxk).
have hOrd (h : forall y, F n y -> norm_domain_interior (NX n) (F n) y)
    (Y Z : C n h) :
  (forall Y' Z' : C n h, Bal n h Y' -> Bal n h Z' ->
    Cong n h Y' Z' -> Y' = Z') ->
  Bal n h Y -> Bal n h Z -> ~ sptNu n h m (Y - Z) x ->
  ~ spt n h m (Y - Z) x.
  have eH : h = @normal_top_base_interior R n := Prop_irrelevance _ _.
  subst h; move=> hU' hY hZ hN.
  exact: (@nu_submanifold_odd_local_unique R h2 n nu m hU'
    Y Z x hNu hY hZ hN).
have hO := @hOrd (hF n) (Lift i) (Lift k) hUnique
  (nu_component_patch_balanced i) (nu_component_patch_balanced k) hM.
pose qi := @component_patch_relative_lift R h2 n j (F n) (hF n) B b
  (Lift i) (triple i) ci.
pose qk := @component_patch_relative_lift R h2 n j (F n) (hF n) B b
  (Lift k) (triple k) ck.
have eVal : set_val qi = set_val qk := congr1 set_val e.
exact: (@nu_submanifold_constancy_patch_overlap R h2 n j (F n) (hF n) B
  (subsetT _) hB (Lift i) (Lift k) _ _ _ _ _ _ _ _ (laws i) (laws k)
  qi qk eVal hO).
Qed.

(** Source for [nu_submanifold_component_patch_positive_support]:
    A nonnegative local patch coefficient is positive precisely
    at the support of its lift, with the original test comparisons
    of 4.1.31(2), p. 390. *)
Lemma nu_submanifold_component_patch_positive_support
    (hB : @is_euclidean_submanifold R n m 1%N B) (i : I) (c : DT) :
  P i c -> (0 < coeff i <-> spt n (hF n) m (Lift i) (set_val c)).
Proof.
move=> hc; pose x := set_val c.
have [W [hW [hWX [hWF [eQ [S [hS hTest]]]]]]] :=
  submanifold_constancy_patch_test_germ (laws i).
have hxW : W x.
  have h : (B `&` W) x by rewrite eQ.
  exact h.2.
split.
- move=> hP; apply: contrapT=> hNo.
  have hNo0 : ~ spt n (hF n) m (Lift i - 0) x by rewrite subr0.
  have [V [hV [hVX [hVF hA]]]] := @current_agreement_near_point
    R h2 n m (F n) (hF n) (Lift i) 0 x Logic.I hNo0.
  have hZero phi
      (hPhi : @current_test_support R h2 n m (F n) (hF n) phi `<=` V) :
      @current_value R h2 n (F n) (hF n) m (Lift i) phi = 0.
    by rewrite (hA phi hPhi) linear0 hom_zeroE.
  have hxB := @connected_component_sub (XT n) B b x (set_valP c).
  have [A [eta hA0]] := @submanifold_vanishing_current_patch R h2 n j
    (F n) (hF n) B (subsetT _) hB (Lift i) V hV hVF hZero x hxB hVX.
  pose d : set_type (P i) := exist _ c (mem_set hc).
  pose qi := @component_patch_relative_lift R h2 n j (F n) (hF n)
    B b (Lift i) (triple i) d.
  pose qa : set_type (A : set (XT n)) :=
    exist _ x (mem_set (submanifold_constancy_patch_point hA0)).
  have hDiff : ~ spt n (hF n) m (Lift i - Lift i) x.
    rewrite subrr=> hAt.
    exact: ((@current_empty_support_iff_zero R h2 n m (F n) (hF n) 0).2
      erefl x hAt).
  have hEq := @nu_submanifold_constancy_patch_overlap R h2 n j
    (F n) (hF n) B (subsetT _) hB (Lift i) (Lift i) _ _ _ _ _ _ _ _
    (laws i) hA0 qi qa erefl hDiff.
  rewrite scale0r in hEq.
  have hUnit := @component_patch_relative_field_unit_mass R h2 n j (F n)
    (hF n) B b (Lift i) (triple i) d.
  have hZ := congr1 (@current_vector_mass R h2 n m) hEq.
  have hNorm := @current_vector_mass_real_norm R h2 n m.
  rewrite (real_seminorm_scale hNorm.1) (ger0_norm (ltW hP)) in hZ.
  change (@current_vector_mass R h2 n m
    (@component_patch_field R h2 n j (F n) (hF n) B D
      (Lift i) (triple i) qi) = 1) in hUnit.
  rewrite hUnit mulr1 (real_seminorm_zero hNorm.1) in hZ.
  by move: hP; rewrite hZ ltxx.
move=> hSupp; apply: contrapT=> hNo.
have eP : coeff i = 0.
  apply/eqP; rewrite eq_le
    (submanifold_constancy_patch_nonnegative (laws i)) andbT.
  by rewrite leNgt; apply/negP.
have hAgree phi
    (hPhi : @current_test_support R h2 n m (F n) (hF n) phi `<=` W) :
    @current_value R h2 n (F n) (hF n) m (Lift i) phi =
    @current_value R h2 n (F n) (hF n) m 0 phi.
  by rewrite (hTest phi hPhi) eP mul0r linear0 hom_zeroE.
have hOutside := @current_support_difference_agreement R h2 n m
  (F n) (hF n) (Lift i) 0 W hW hAgree.
rewrite subr0 in hOutside.
exact: (hOutside x hSupp).2 hxW.
Qed.
End NuSubmanifoldComponentPatches.
