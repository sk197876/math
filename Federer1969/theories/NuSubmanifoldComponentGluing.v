(** Federer (1969), 4.1.31(2), p. 390, and 4.2.26, p. 432.
    Connectedness glues the weighted fields of the balanced
    local patches, giving one positive coefficient and an
    orienting field on the actual original component. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology
  Hom CurrentSpaces CurrentCoefficientNorms CurrentSupportAgreement
  CurrentSupportExtensionality CurrentBoundary EuclideanSubmanifoldUP
  SubmanifoldConstancyPatchUP SubmanifoldComponentConstancyUP
  SubmanifoldComponentPatchTopology SubmanifoldComponentPatchField
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions
  FlatChainsModNuCongruence
  NuRepresentativeDefinition NuSubmanifoldLocalSupport NuSubmanifoldLocalLift
  NuSubmanifoldComponentPatches PositiveUnitFieldPatchGluing
  ConnectedSetType ExteriorGrading ExteriorNorm AssociatedSubspace
  SubmanifoldOrientationUP TangentConeUP TangentConeLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldComponentGluing.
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
Local Notation V := (exterior_power (X n) m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 (X n) (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation I := (@nu_submanifold_component_patch R h2 n j nu U hU T B b).
Local Notation Lift := (@nu_component_patch_lift R h2 n j nu U hU T B b).
Local Notation triple := (@nu_component_patch_triple R h2 n j nu U hU T B b).
Local Notation base i := (@component_patch_base R h2 n j (F n) (hF n)
  B D (Lift i) (triple i)).
Local Notation Q i := (@component_patch_carrier R h2 n j (F n) (hF n)
  B D (Lift i) (triple i)).
Local Notation coeff i := (@component_patch_coefficient R h2 n j (F n) (hF n)
  B D (Lift i) (triple i)).
Local Notation eta i := (@component_patch_field R h2 n j (F n) (hF n)
  B D (Lift i) (triple i)).
Local Notation laws i := (@component_patch_laws R h2 n j (F n) (hF n)
  B D (Lift i) (triple i)).
Local Notation P i := (@component_patch_on_component R h2 n j (F n) (hF n)
  B b (Lift i) (triple i)).
Local Notation theta i := (@component_patch_relative_field R h2 n j
  (F n) (hF n) B b (Lift i) (triple i)).
Local Notation lift i := (@component_patch_relative_lift R h2 n j
  (F n) (hF n) B b (Lift i) (triple i)).
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hCover : forall c : DT, exists i : I, P i c.
Hypothesis hAnchor : exists x, D x /\ @nu_local_integral_flat_support
  R h2 n nu U hU m T x.
Hypothesis hUnique : forall S1 S2 : C n (hF n),
  Bal n (hF n) S1 -> Bal n (hF n) S2 -> Cong n (hF n) S1 S2 -> S1 = S2.
Hypothesis hNu : (0 < nu)%N.

(** Source for [nu_submanifold_component_field_gluing]:
    The original connected-component argument on p. 390 applies
    to the compatible representatives of the modular local germs. *)
Theorem nu_submanifold_component_field_gluing :
  exists r : R, exists zeta : DT -> VT,
    0 < r /\ @is_submanifold_orienting_field R h2 n m D zeta /\
    (forall i : I, coeff i = r) /\
    forall (i : I) (c : set_type (P i)), zeta (set_val c) = theta i c.
Proof.
have hConnected := @connected_set_type (XT n) D
  (@component_connected (XT n) B b).
have hOpen i := @component_patch_on_component_open R h2 n j (F n) (hF n)
  B b (Lift i) (triple i).
have hNonnegative i := submanifold_constancy_patch_nonnegative (laws i).
have hContinuous i := @component_patch_relative_field_continuous R h2 n j
  (F n) (hF n) B b (Lift i) (triple i).
have hUnit i := @component_patch_relative_field_unit_mass R h2 n j
  (F n) (hF n) B b (Lift i) (triple i).
have hWeighted := @nu_submanifold_component_patch_weighted_agreement R h2
  n j nu U hU T B b hUnique hNu hB.
have hPositive : exists i : I, exists c : DT, P i c /\ 0 < coeff i.
  have [x [hXD hXS]] := hAnchor.
  pose c : DT := exist _ x (mem_set hXD).
  have [i hc] := hCover c.
  exists i, c; split; first exact hc.
  apply: (@nu_submanifold_component_patch_positive_support R h2 n j nu
    U hU T B b hB i c hc).2.
  have hLift := @nu_component_patch_agreement R h2 n j nu U hU T B b i x hc.
  have hNuS := (@nu_submanifold_local_lift_support R h2 n nu m U hU T
    (Lift i) x hLift).1 hXS.
  exact: (@federer_4_2_26_support_subset R h2 n (F n) (hF n) nu m
    (Lift i) (rectifiable_current_is_integral_flat
      (nu_component_patch_balanced i).1)
    x hNuS).
have [r [zeta [hR [hZeta [hMass hAgree]]]]] :=
  @positive_unit_field_patch_gluing R DT V VN hVN I (fun i => P i)
    (fun i => coeff i) (fun i => theta i) hConnected hOpen hCover
    hNonnegative hContinuous hUnit hWeighted hPositive.
have hOrientation : @is_submanifold_orienting_field R h2 n m D zeta.
  constructor; first exact: hZeta.
  - move=>c; have [i hc] := hCover c.
    pose d : set_type (P i) := exist _ c (mem_set hc).
    change (simple (zeta (set_val d))).
    rewrite (@hAgree i d).2.
    exact: submanifold_orienting_simple
      (submanifold_constancy_patch_orientation (laws i)) (lift i d).
  - move=>c; have [i hc] := hCover c.
    pose d : set_type (P i) := exist _ c (mem_set hc).
    change (EN (zeta (set_val d)) = 1).
    rewrite (@hAgree i d).2.
    exact: submanifold_orienting_unit
      (submanifold_constancy_patch_orientation (laws i)) (lift i d).
  - move=>c; have [i hc] := hCover c.
    pose d : set_type (P i) := exist _ c (mem_set hc).
    pose q := lift i d.
    have [W [hW [hWb [hWU [hBQ [S [hS hComparison]]]]]]] :=
      submanifold_constancy_patch_test_germ (laws i).
    have hCarrier : D `&` W = Q i.
      apply/seteqP; split.
      + move=>x [hxC hxW]; rewrite -hBQ; split; last exact hxW.
        exact: (@connected_component_sub (XT n) B b x hxC).
      + move=>x hxQ; split.
        * exact: (@submanifold_component_patch_inside R h2 n j (F n) (hF n)
            B b (Lift i) (triple i) x hxQ).
        * have h : (B `&` W) x by rewrite hBQ.
          exact h.2.
    have hWc : W (set_val c).
      have h : (B `&` W) (set_val c) by rewrite hBQ.
      exact h.2.
    have hInterior : norm_domain_interior (NX n) W (set_val c).
      exact: (@norm_domain_interior_neighbourhood R (X n) (NX n) (hNX n)
        W (set_val c)).2 (open_nbhs_nbhs (conj hW hWc)).
    have hTangent : norm_tangent_cone (NX n) D (set_val c) =
        norm_tangent_cone (NX n) (Q i) (set_val c).
      rewrite -hCarrier.
      exact: esym (@norm_tangent_open_restriction R (X n) (NX n)
        D W (set_val c) hInterior).
    have hValue : zeta c = eta i q := (@hAgree i d).2.
    rewrite hTangent hValue.
    exact: submanifold_orienting_tangent
      (submanifold_constancy_patch_orientation (laws i)) q.
have hLabels i : coeff i = r.
  pose d : set_type (P i) := exist _ (base i)
    (mem_set (submanifold_constancy_patch_point (laws i))).
  exact: (@hAgree i d).1.
exists r,zeta; split; first exact hR.
split; first exact hOrientation.
split; first exact hLabels.
by move=> i c; exact: (@hAgree i c).2.
Qed.
End NuSubmanifoldComponentGluing.
