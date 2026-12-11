(** Federer (1969), 4.2.26, p. 431. Translation
    conditions for the possible ordinary lifts of a class. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  NormalisedCurrentSealed
  IntegralCurrentClassesUP RectifiableCurrentBasic PolyhedralCurrentUnion
  CubicalRetraction CubicalRetractionSymmetry EuclideanLebesgueDimensions
  AdmissibleDeformationUP DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremTranslation DeformationTheoremNull
  MeasureAlmostUP NuDeformationTranslationIntegral
  NuDeformationPairedTranslationAdmissible.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitClassEvents.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable p : nat.
Local Notation C := (@current_space R h2 n Full hFull p).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull p).
Local Notation Poly := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation rep := (@is_integration_representable_current R h2 n p Full
  hFull).
Local Notation spt := (@current_support R h2 n Full hFull p).
Local Notation E0 := (current_domain R n Full).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation v a := (@deformation_weight R n p a).
Local Notation u x := (@cubical_retraction_weight R n p x).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variable T : C.

(** Source for [nu_deformation_rectifiable_lift_event]:
    almost every translation in the cube has the
    weighted integrability of the rectifiable lift in
    Federer 4.2.26, p. 431, by 4.2.7(1) and 4.2.9. *)
Lemma nu_deformation_rectifiable_lift_event :
  (0 < n)%N -> (p <= n)%N -> Rect T ->
  exists (hT : rep T) (N : set E), Leb N = 0%E /\
  forall a, Cube a -> ~ N a ->
    (W (@deformation_variation R h2 n p T hT) p a < +oo)%E /\
    (@NormalisedCurrent.measure R h2 n p Full hFull T hT
      [set z : E0 | v a (set_val z) = (0%R : R)] = 0)%E /\
    (admissible_weight_integral (v a) hT p < +oo)%E.
Proof.
move=> hn hp [K hR].
have hFin := rectifiable_current_finite_mass hR.
pose hT := @current_finite_mass_representation R h2 n p Full hFull T hFin.
pose rho := @deformation_variation R h2 n p T hT.
have [hm hr] := @deformation_variation_laws R h2 n p T hT.
have hTot : (rho setT < +oo)%E.
  by rewrite /rho deformation_variation_total.
pose Good := [set a | (W rho p a < +oo)%E].
pose N := Cube `\` Good.
have hN : Leb N = 0%E.
  exact: (@nu_deformation_weighted_integral_finite_almost R n p rho hp hm hr
  hTot).
exists hT, N; split=> // a ha hAvoid.
have hWa : (W rho p a < +oo)%E.
  apply: contrapT=> h; apply: hAvoid.
  exact: conj ha h.
have hI := (@nu_deformation_weighted_integral_laws R n rho p a hm hr).1.
have [hNull hBd] := @deformation_translation_bound R h2 n p a p T hT _ hI hWa.
have hSet : [set z : E0 | v a (set_val z) = 0] =
    [set z : E0 | u (set_val z + a) = 0].
  apply/seteqP; split=> z /= hz; last by rewrite /deformation_weight hz mul0r.
  move: hz; rewrite /deformation_weight=> /eqP.
  by rewrite mulf_eq0 invr_eq0 pnatr_eq0 (negbTE (lt0n_neq0 hn)) orbF=> /eqP.
split; first exact hWa.
split; first by rewrite hSet.
have hRes := @deformation_weight_integral_le R h2 n p p a p T hT hn
  (leqnn p) hNull.
apply: le_lt_trans hRes _.
apply: lte_mul_pinfty.
- by rewrite lee_fin exprn_ge0 ?ler0n.
- by rewrite fin_numE.
exact: le_lt_trans hBd hWa.
Qed.

(** Source for [nu_deformation_polyhedral_lift_event]:
    the singular set avoided by the translated support
    of the polyhedral lift in Federer 4.2.9(8), (9),
    p. 407, also used in 4.2.26, p. 431. *)
Lemma nu_deformation_polyhedral_lift_event :
  Poly T -> exists N : set E, Leb N = 0%E /\
  forall a, ~ N a -> forall x, spt T x -> 0 < u (x + a).
Proof.
move=> hP.
exists [set a | exists2 x, spt T x & u (x + a) = 0]; split.
  exact: deformation_polyhedral_bad_null
  (integral_polyhedral_union_is_polyhedral hP).
move=> a ha x hx.
rewrite lt_neqAle.
have /andP [-> _] := federer_4_2_6_weight_bounds p (x + a).
rewrite andbT eq_sym; apply/eqP=> h0; apply: ha.
by exists x.
Qed.
End NuDeformationUnitClassEvents.
