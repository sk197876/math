(** Federer (1969), 4.2.9 and 4.2.26, pp. 406 and 431.
    Integral approximants and their correction currents are
    admissible simultaneously at almost every translation,
    with each weighted integral taken in its natural degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed NormalisedCurrentSealed IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentBasic ExtendedRealOrderTopology
  PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureFiniteUpperApproximant RadonMeasureUP
  EuclideanLebesgueDimensions CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionIntegralSimplex AdmissibleDeformationUP
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremTranslation DeformationTheoremDecomposition
  NuDeformationTranslationIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationPairedTranslationAdmissible.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space ip).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation M d := (@CurrentMass.value R h2 n d Full hFull).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation Adeg d a T :=
  (is_admissible_degree_current (fun x => u d (x + a)) T).
Local Notation Aall d a T :=
  (is_admissible_current (@deformation_weight R n d a) T).
Variable K : smooth_compact_set hNX Full.
Local Notation Intg d :=
  (@is_integral_current_supported_in R h2 n Full hFull d K).
Local Notation Normal d T hT :=
  (@integral_current_normal_supported R h2 n Full hFull K d T hT).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).

(** Source for [nu_deformation_integral_variation]: use the actual
    ordinary variation of an integral approximant in the average
    of Federer 4.2.7(1), as used in 4.2.26, p. 431. *)
Definition nu_deformation_integral_variation d (T : C d) (hT : Intg d T) :
    set E -> \bar R :=
  @deformation_variation R h2 n d T (Normal d T hT).1.1.1.

(** Source for [nu_deformation_integral_variation_laws]:
    the ordinary Radon variation and its finite mass in
    Federer 4.1.7 and 4.1.24, used in 4.2.26, p. 431. *)
Lemma nu_deformation_integral_variation_laws d (T : C d) (hT : Intg d T) :
  let rho := @nu_deformation_integral_variation d T hT in
  [ /\ is_measure rho, is_radon_measure rho, rho setT = M d T &
    (rho setT < +oo)%E ].
Proof.
have [hM hR] := deformation_variation_laws (Normal d T hT).1.1.1.
have eM := deformation_variation_total (Normal d T hT).1.1.1.
rewrite /= /nu_deformation_integral_variation.
split=> //; rewrite eM.
exact: (rectifiable_current_finite_mass
  (integral_current_is_rectifiable_supported hT)).
Qed.

(** Source for [nu_deformation_weighted_integral_finite_almost]:
    Federer 4.2.9, p. 406. The finite mean of 4.2.7 gives
    a finite weighted integral at almost every translation. *)
Lemma nu_deformation_weighted_integral_finite_almost
    d (rho : set E -> \bar R) :
  (d <= n)%N -> is_measure rho -> is_radon_measure rho ->
  (rho setT < +oo)%E -> measure_almost_everywhere_on Leb Cube
    [set a | (W rho d a < +oo)%E].
Proof.
move=> hd hM hR hFin.
pose F := partial_function_zero_extension (0 : extended_real_line R)
  Cube (partial_function_total (W rho d)).
have hI : is_measure_integral Leb F
    ('C(n, d)%:R%:E * rho setT * Leb Cube)%E.
  exact: (nu_deformation_weighted_integral_average hM hR hd).
have eI := measure_upper_integral_unique
  (measure_upper_integral_specification Leb F) hI.2.1.
have hUpper : (measure_upper_integral Leb F < +oo)%E.
  have hF : rho setT \is a fin_num.
    by rewrite ge0_fin_numE //; exact: measure_nonnegative.
  by rewrite eI (@cubical_unit_cube_measure R n) -(fineK hF) -!EFinM ltry.
have hAlmost := finite_upper_integral_below_infinity_almost
  (euclidean_lebesgue_is_measure R n) hUpper.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
  _ hAlmost) => a [v [hv hvFin]] ha.
have hF : partial_function_graph F a (W rho d a).
  apply/partial_function_zero_extension_graph; by left.
change (W rho d a < +oo)%E.
by rewrite (partial_function_single_valued hF hv).
Qed.

(** Source for [nu_deformation_integral_natural_degree_admissible]:
    Federer 4.2.9, p. 406, with the original unscaled weight. *)
Lemma nu_deformation_integral_natural_degree_admissible
    d a (T : C d) (hT : Intg d T) :
  (W (@nu_deformation_integral_variation d T hT) d a < +oo)%E ->
  Adeg d a T.
Proof.
move=> hFin.
have [hM hR _ _] := nu_deformation_integral_variation_laws hT.
have hI := (nu_deformation_weighted_integral_laws d a hM hR).1.
pose hN := (Normal d T hT).1.
split=> // hRep.
have eRep : hRep = hN.1.1 := Prop_irrelevance _ _.
subst hRep.
have [hZ hB] := @deformation_translation_bound R h2 n d a d T hN.1.1
  _ hI hFin.
by split=> //; exact: le_lt_trans hB hFin.
Qed.

(** Source for [nu_deformation_integral_natural_degree_almost]:
    the ordinary admissibility premise in Federer 4.2.9,
    p. 406, to apply to integral approximants in 4.2.26. *)
Lemma nu_deformation_integral_natural_degree_almost d (T : C d) :
  (d <= n)%N -> Intg d T ->
  measure_almost_everywhere_on Leb Cube [set a | Adeg d a T].
Proof.
move=> hd hT.
have [hM hR _ hF] := nu_deformation_integral_variation_laws hT.
have h := nu_deformation_weighted_integral_finite_almost hd hM hR hF.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono
  (euclidean_lebesgue_is_measure R n) _
  (proj1 (measure_almost_everywhere_on_implication _ _ _) h)).
move=> a ha hCube.
exact: (@nu_deformation_integral_natural_degree_admissible d a T hT
  (ha hCube)).
Qed.

(** Source for [nu_deformation_cubical_event_and]:
    take the intersection of two almost-everywhere requirements
    on the cube, as in Federer 2.3.2(6) and 4.2.9. *)
Lemma nu_deformation_cubical_event_and (P Q : set E) :
  measure_almost_everywhere_on Leb Cube P ->
  measure_almost_everywhere_on Leb Cube Q ->
  measure_almost_everywhere_on Leb Cube (P `&` Q).
Proof.
move=> hP hQ; apply/measure_almost_everywhere_on_implication.
have hBoth := measure_almost_everywhere_and
  (euclidean_lebesgue_is_measure R n)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) hP)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) hQ).
apply: (measure_almost_everywhere_mono
  (euclidean_lebesgue_is_measure R n) _ hBoth).
by move=> a [ha hb] hCube; split; [exact: ha|exact: hb].
Qed.

(** Source for [nu_deformation_countable_cubical_event]:
    use the countable almost-everywhere intersection of
    Federer 2.3.2(6) for the approximants in 4.2.26, p. 431. *)
Lemma nu_deformation_countable_cubical_event (P : nat -> set E) :
  (forall i, measure_almost_everywhere_on Leb Cube (P i)) ->
  measure_almost_everywhere_on Leb Cube [set a | forall i, P i a].
Proof.
move=> hP; apply/measure_almost_everywhere_on_implication.
pose Q i := [set a | Cube a -> P i a].
have hQ i : measure_almost_everywhere Leb (Q i).
  by apply/measure_almost_everywhere_on_implication.
have hAll := measure_almost_everywhere_countable
  (euclidean_lebesgue_is_measure R n) (countableP (@setT nat))
  (fun i _ => hQ i).
apply: (measure_almost_everywhere_mono
  (euclidean_lebesgue_is_measure R n) _ hAll).
move=> a ha hC i; exact: (ha i I hC).
Qed.

(** Source for [nu_deformation_natural_boundary_admissible]:
    Federer 4.2.9, p. 406, takes the unscaled cubical weight of
    the boundary in the boundary's own degree. *)
Definition nu_deformation_natural_boundary_admissible d a : C d -> Prop :=
  match d as k return C k -> Prop with
  | 0%N => fun _ => True
  | j.+1 => fun P => Adeg j a (Bd j P)
  end.

(** Source for [nu_deformation_integral_admissible_almost]:
    apply both unscaled-degree estimates to the ordinary
    current and its boundary, as in Federer 4.2.9, p. 406. *)
Lemma nu_deformation_integral_admissible_almost d (T : C d) :
  (0 < n)%N -> (d <= n)%N -> Intg d T ->
  measure_almost_everywhere_on Leb Cube [set a | Adeg d a T /\
    nu_deformation_natural_boundary_admissible a T /\ Aall d a T].
Proof.
move=> hn; case: d T => [|j] T hd hT.
  have h := nu_deformation_integral_natural_degree_almost hd hT.
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono
    (euclidean_lebesgue_is_measure R n) _
    (proj1 (measure_almost_everywhere_on_implication _ _ _) h)).
  move=> a ha hCube; have h0 := ha hCube; split=> //; split; first exact I.
  exact: (@deformation_degree_admissible R h2 n 0 0 a 0 T hn
    (leqnn 0) h0).
have h := nu_deformation_integral_natural_degree_almost hd hT.
have hBd := nu_deformation_integral_natural_degree_almost
  (leq_trans (leqnSn j) hd) (integral_current_boundary_supported hT).
apply/measure_almost_everywhere_on_implication.
have hBoth := measure_almost_everywhere_and
  (euclidean_lebesgue_is_measure R n)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) h)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) hBd).
apply: (measure_almost_everywhere_mono
  (euclidean_lebesgue_is_measure R n) _ hBoth).
move=> a [ha hb] hCube; split; first exact: ha.
split; first exact: hb.
exact: (deformation_current_admissible hn (ha hCube) (hb hCube)).
Qed.
End NuDeformationPairedTranslationAdmissible.
