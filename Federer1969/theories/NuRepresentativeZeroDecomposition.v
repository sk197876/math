(** Federer (1969), 4.2.26, p. 430. Existence of a representative
    modulo nu in degree zero, using the original integer point
    current laws of 4.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology finmap.
From Federer Require Import Hom Bilinear
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  InnerNorm InnerMetric NormDifferentialUP HilbertFormCompactness
  SmoothCompactSet
  AlternatingZero CurrentSpaces CurrentPointEvaluation CurrentEvaluation
  CurrentDirac CurrentZeroCovectorMaps CurrentTestPointValues
  CurrentCoefficientNorms CurrentTestValueLaws
  CurrentFinitePointTestBasis CurrentOpenAmbientVariationSealed
  CurrentFiniteMassRepresentation CurrentDiracDensity
  IntegralCurrentClassesUP RectifiableZeroPolyhedral RectifiableCurrentBasic
  IntegralPolyhedralZeroPointAction FiniteIntegerPointActionUP
  VitaliNonmeasurableSet TopologicalGroupUP
  HausdorffMeasure HausdorffClosedCoverAgreement
  MeasureUP MeasureAlmostUP MeasureAlmostBasic BorelRegularMeasureUP
  MeasureDensity SummableRealFunctionUP
  NuRepresentativeDefinition NuRepresentativeDensityBound
  NuRepresentativeSignedBalance NuRepresentativeZeroPoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_rectifiable_zero_point_coefficients]: the
    distinct signed point coefficients of a rectifiable zero-current,
    using Federer 4.1.24, p. 381, as used in 4.2.26, pp. 430–431. *)
Lemma nu_rectifiable_zero_point_coefficients (R : realType)
    (h2 : (1 + 1 : R) != 0) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU 0%N) :
  @is_rectifiable_current R h2 n U hU 0%N T ->
  exists (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (F : {fset R_n R n}) (z : R_n R n -> int),
    (forall x, x \in F -> smooth_compact_carrier K x) /\
    T = @nu_zero_point_sum R h2 n U hU F z.
Proof.
move=> [K hT].
pose X := R_n R n.
pose DT := @current_test_space R h2 n U hU 0%N.
pose ev := @current_test_value R h2 n U hU 0%N.
pose cv := @current_value R h2 n U hU 0%N.
pose coeff (phi : DT) x := zero_form_value (ev phi x).
have hPoly := (@rectifiable_zero_polyhedral_iff R h2 n U hU K T).1 hT.
have [F [hFK hAct]] := @integral_polyhedral_zero_finite_integer_point_action
  R h2 n U hU K T hPoly.
have hFU x (hx : x \in F) : U x := smooth_compact_in_domain K x (@hFK x hx).
have [gamma [hCoordinates _]] := @current_finite_point_test_basis_exists
  R h2 n U hU F hFU.
have hInteger (i : F) : @real_integers R (cv T (gamma i)).
  apply: (finite_integer_point_action_integrality (phi := gamma i) hAct).
  move=> x hx; pose j : F := [` hx]%fset.
  change (@real_integers R (coeff (gamma i) (val j))).
  rewrite /coeff /ev (hCoordinates i j); case: ifP => _.
  - by exists 1%Z; rewrite mulr1z.
  exact: subgroup_unit (@real_integers_subgroup R).
pose a (i : F) : int := projT1 (cid (hInteger i)).
pose z (x : X) : int := \sum_(i : F | val i == x) a i.
have hZ i : z (val i) = a i.
  rewrite /z (bigD1 i) ?eqxx //= big1 ?addr0 //.
  move=> j /andP [/eqP hEq /eqP hNe].
  exact (False_rect _ (hNe (val_inj hEq))).
have hZV i : ((z (val i))%:~R : R) = cv T (gamma i).
  by rewrite hZ; exact: esym (projT2 (cid (hInteger i))).
pose P := @nu_zero_point_sum R h2 n U hU F z.
have hSum : T = P.
  apply: (@current_values_extensional R h2 n 0%N U hU) => phi.
  pose beta : DT := \sum_(i : F) (coeff phi (val i)) *: gamma i.
  have hBasis x : x \in F -> coeff beta x = coeff phi x.
    move=> hx; pose j : F := [` hx]%fset.
    pose E := hom_comp (@current_zero_form_coefficient R n)
      (@current_test_point_value_map R h2 n 0%N U hU (val j)).
    change (E beta = coeff phi (val j)).
    have hDiagonal : E ((coeff phi (val j)) *: gamma j) = coeff phi (val j).
      rewrite linearZ; change (coeff phi (val j) * coeff (gamma j) (val j) =
        coeff phi (val j)).
      by rewrite /coeff /ev hCoordinates eqxx mulr1.
    rewrite /beta linear_sum (bigD1 j) //= big1 ?addr0.
      exact hDiagonal.
    move=> i hIJ; change (E ((coeff phi (val i)) *: gamma i) = 0).
    rewrite (linZ (hom_linear E)).
    change (coeff phi (val i) * coeff (gamma i) (val j) = 0).
    by rewrite /coeff /ev hCoordinates (negPf hIJ) mulr0.
  rewrite (finite_integer_point_action_locality (phi := phi) (psi := beta)
    hAct (fun x hx => esym (@hBasis x hx))).
  change ((hom_as_linear (cv T)) beta = cv P phi).
  rewrite /beta linear_sum /P /nu_zero_point_sum current_value_finite_sum.
  apply: eq_bigr => i _.
  rewrite linearZ current_value_scale dirac_current_evaluation hZV.
  change (coeff phi (val i) * cv T (gamma i) =
    cv T (gamma i) * coeff phi (val i)).
  exact: mulrC.
exists K,F,z; by split.
Qed.

(** Source for [nu_representative_zero_decomposition]: the first
    paragraph of Federer 4.2.26, p. 430, in the zero-dimensional
    case. The finite point basis extracts the actual signed
    multiplicities, after all coincidences and cancellations. *)
Theorem nu_representative_zero_decomposition (R : realType)
    (h2 : (1 + 1 : R) != 0) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (nu : nat) (hnu : (0 < nu)%N)
    (T : @current_space R h2 n U hU 0%N) :
  @is_rectifiable_current R h2 n U hU 0%N T ->
  exists S Q : @current_space R h2 n U hU 0%N,
    @nu_representative R h2 n U hU nu 0%N S /\
    @is_rectifiable_current R h2 n U hU 0%N Q /\
    T = S + (nu%:R : R) *: Q.
Proof.
move=> hT.
have [K [F [z [hFK hSum]]]] :=
  @nu_rectifiable_zero_point_coefficients R h2 n U hU T hT.
pose X := R_n R n.
pose delta := @dirac_current R h2 n U hU.
pose r x := nu_signed_residue nu (z x).
pose q x := nu_signed_quotient nu (z x).
pose S := @nu_zero_point_sum R h2 n U hU F r.
pose Q := @nu_zero_point_sum R h2 n U hU F q.
have hSK := @nu_zero_point_sum_rectifiable R h2 n U hU K F hFK r.
have hQK := @nu_zero_point_sum_rectifiable R h2 n U hU K F hFK q.
have hSR :=
  current_finite_mass_representation (rectifiable_current_finite_mass hSK).
exists S,Q; split; last split.
- split; first by exists K.
  exists hSR => A.
  pose IT := inner_metric_space (@euclidean_inner_productP R n).
  pose H := @hausdorff_measure R IT 0%N.
  pose VN := @current_vector_mass R h2 n 0%N.
  pose f x := VN (@nu_zero_point_density R n F r x).
  pose c := (nu%:R / 2 : R).
  have hH := @hausdorff_measure_is_measure R IT 0%N.
  have hReg := borel_regular_is_regular hH
    (@hausdorff_measure_borel_regular R IT 0%N).
  have hc : 0 < c by rewrite /c divr_gt0 ?ltr0n.
  have hBound x : f x <= c.
    have e : f x = if x \in F then `|((r x)%:~R : R)| else 0.
      exact: (@nu_zero_point_norm R h2 n F r x).
    rewrite e; case: ifP => _; last exact: ltW hc.
    exact: (@nu_signed_balance_laws R nu hnu (z x)).2.
  have hAE : measure_almost_everywhere H [set x | f x <= c].
    exact: (measure_almost_everywhere_mono hH
      (fun x _ => hBound x) (measure_almost_everywhere_true hH)).
  rewrite (@nu_zero_point_sum_variation R h2 n U hU K F hFK r hSR).
  exact: (@nu_density_bound_from_ae R X H hH f c hReg hc hAE A).
- by exists K.
rewrite hSum /S /Q /nu_zero_point_sum scaler_sumr -big_split.
apply: eq_bigr => i _.
change ((z (val i))%:~R *: delta (val i) =
  (r (val i))%:~R *: delta (val i) +
  (nu%:R : R) *: ((q (val i))%:~R *: delta (val i))).
rewrite [(nu%:R : R) *: (_ *: _)]scalerA -scalerDl.
by rewrite (@nu_signed_balance_laws R nu hnu (z (val i))).1.
Qed.
