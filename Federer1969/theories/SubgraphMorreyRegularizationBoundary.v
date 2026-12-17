(** Federer (1969), 4.5.15, pp. 510–511. Use the
    regularisation of 4.5.9, p. 488, and the
    boundary commutation of 4.1.18, p. 375, to
    identify the smoothed boundary density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear Annihilator RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP NormClassOneLinearPostcompose NormRegularity NormRegularityLinearMaps
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric LaplacianRadialProfile
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant CovectorProducts
  AlternatingForms AlternatingPairing PairingLinear OneFormIdentification OneCovectorInterior
  EuclideanCoordinateForms ExteriorDifferentialTensor EuclideanTopScalarCoordinate EuclideanTopCurrentMass DualityBasis
  CurrentSpaces CurrentVectorSpaces CurrentCoefficientNorms CurrentBoundary
  CurrentDensityAction CurrentOpenDensityActionUP CurrentDensityUniqueness
  CurrentDomainTransport CurrentDomainTransportDensityAction CurrentSmoothLebesgue
  CurrentSmoothLebesgueBoundary CurrentSmoothLebesgueInjective
  SmoothFunctionSpaceUP SmoothFunctionSpaceLaws SmoothGlobalFirstDifferential
  SmoothCurrentDivergence CurrentDivergenceMap DivergenceCoordinates DivergenceSealed
  TranslatedKernelTestSealed SmoothingKernelUP SmoothingDilationUP SmoothingDilationSealed
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius CurrentSmoothingOperators
  CurrentSmoothingSmoothDensity CurrentSmoothingExteriorDerivative
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP NormalTopCoefficient SubgraphCurrentStatement
  SubgraphSmoothingEvenKernel SubgraphSmoothingFunction SubgraphProjectedMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyRegularizationBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation hB := (@normal_top_base_interior R n).
Local Notation C h d := (@current_space R h2 n Full h d).
Local Notation bd h := (@current_boundary R h2 n j Full h).
Local Notation V d := (exterior_power X d).
Local Notation A d := (A_m X R^o d).
Local Notation VN d := (@current_vector_mass R h2 n d).
Local Notation hVN d := (@current_vector_mass_real_norm R h2 n d).
Local Notation AN d := (@current_form_comass R h2 n d).
Local Notation hAN d := (@current_form_comass_real_norm R h2 n d).
Local Notation E d := (@current_vector_smooth_space R h2 n Full hU d).
Local Notation vv d := (@current_vector_smooth_value R h2 n Full hU d).
Local Notation hV d := (@current_vector_smooth_space_laws R h2 n Full hU d).
Local Notation F d := (@current_smooth_space R h2 n Full hU d).
Local Notation fv d := (@current_smooth_value R h2 n Full hU d).
Local Notation hF d := (@current_smooth_space_laws R h2 n Full hU d).
Local Notation tv d := (@current_test_value R h2 n Full hU d).
Local Notation tr d h h' := (@current_domain_transport R h2 n Full h Full (erefl Full) h' d).
Local Notation plain d := (@current_smooth_lebesgue_map R h2 n d).
Local Notation phi := (@subgraph_smoothing_even_kernel R n).
Local Notation hPhi := (@subgraph_smoothing_even_kernel_laws R n).
Local Notation family := (@SmoothingDilation.value R n phi).
Local Notation hDilation := (@SmoothingDilation.laws R n phi).
Local Notation smooth d := (@current_smoothing R h2 n d phi family hPhi hDilation).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation coord := (@euclidean_top_scalar_coordinate R h2 n).
Local Notation div := (@smooth_current_divergence R h2 n j Full hU).
Local Notation partials L := ([ffun i => L (@coordinate_basis R n i)] : X).

Variable e : R.
Hypothesis he : 0 < e.
Local Notation k := (family e).
Local Notation hSmooth := (@smoothing_dilation_smooth R n phi hPhi family hDilation e he).
Local Notation hOff := (@smoothing_dilation_zero_beyond_radius R n phi family hPhi hDilation e he).
Local Notation kernel d := (@TranslatedKernelTest.value R n (A d) (AN d) (hAN d)
  (F d) (fv d) (hF d) k hSmooth e hOff).

(** Source for [subgraph_morrey_smoothed_kernel_action]:
    the translated-kernel formula of Federer 4.1.2,
    p. 347, in the smooth density representation of
    4.1.18, pp. 374–376. The kernel is even as in
    the regularisation of 4.5.9, p. 488. *)
Local Lemma subgraph_morrey_smoothed_kernel_action d (P : C hU d) (v : X -> V d) :
  @is_current_density_action R h2 n d Leb v P ->
  exists a : E d, smooth d P e = plain d a /\
    forall x (theta : A d), is_measure_integral Leb
      (real_total_integrand (fun y => k (x-y) * pairing (v y) theta))
      (pairing (vv d a x) theta)%:E.
Proof.
move=> hP.
have [a [hA hK]] := @current_smoothing_smooth_density_exists R h2 n d
  phi family hPhi hDilation e he P.
exists a; split.
  exact: (@current_density_action_unique R h2 n d Leb (vv d a) _ _ hA
    (@current_smooth_lebesgue_action R h2 n d a)).
move=> x theta.
have h := hP (kernel d x theta).
have hVal y : tv d (kernel d x theta) y = k (y-x)*:theta.
  exact: (@TranslatedKernelTest.laws R n (A d) (AN d) (hAN d)
    (F d) (fv d) (hF d) k hSmooth e hOff x theta y).
have eTest : (fun y => pairing (v y) (tv d (kernel d x theta) y)) =
    (fun y => k (x-y) * pairing (v y) theta).
  apply: funext=> y.
  rewrite hVal (bilZr (@pairing_bilinear R X R^o d)).
  have eY : y-x = -(x-y) by rewrite opprB.
  by rewrite eY (subgraph_smoothing_dilation_even hDilation he).
by rewrite eTest -(hK x theta) in h.
Qed.

(** Source for [subgraph_morrey_smoothed_divergence_mass]:
    the coordinate divergence of Federer 4.1.6,
    p. 354, for a top field, and the contraction norm
    of 1.7.8, p. 34. The coordinate sum is the
    Euclidean norm of the scalar differential. *)
Local Lemma subgraph_morrey_smoothed_divergence_mass (a : E n) x :
  let M := @smooth_global_first_differential R X (V n) N (VN n) hN (hVN n)
    (E n) (@current_vector_smooth_derivatives R h2 n Full hU n) a x in
  let L := hom_comp coord M in
  VN j (vv j (div a) x) = N (partials L).
Proof.
move=> M L.
have hD : vv j (div a) x = @Divergence.value R h2 n j M.
  by rewrite (@smooth_current_divergence_values R h2 n j Full hU a x Logic.I)
    /current_divergence_map hom_compE.
have hL := @dual_basis_expansion R X n (@coordinate_basis R n) (@coordinate_basisP R n) L.
have hTop z : M z = L z *: top := euclidean_top_scalar_reconstruction h2 (M z).
have eDiv : vv j (div a) x = positive_one_covector_interior h2 top (one_form L).
  pose J := @HomMap R (A 1) (V j) (positive_one_covector_interior h2 top)
    (introT (asboolP _) ((@positive_one_covector_interior_bilinear R h2 X j).2 top)).
  have eOne : one_form L = \sum_i L (@coordinate_basis R n i) *: euclidean_coordinate_form i.
    rewrite {1}hL linear_sum; apply: eq_bigr=> i _.
    by rewrite linearZ euclidean_coordinate_dual_basis.
  rewrite hD divergence_coordinate_formula.
  change ((\sum_i positive_one_covector_interior h2 (M (@coordinate_basis R n i))
      (euclidean_coordinate_form i)) = J (one_form L)).
  rewrite eOne linear_sum.
  apply: eq_bigr=> i _.
  change (positive_one_covector_interior h2 (M (@coordinate_basis R n i))
      (euclidean_coordinate_form i) = positive_one_covector_interior h2 top
      (L (@coordinate_basis R n i) *: euclidean_coordinate_form i)).
  by rewrite hTop (bilZl (@positive_one_covector_interior_bilinear R h2 X j))
    (bilZr (@positive_one_covector_interior_bilinear R h2 X j)).
have hE : (VN j (vv j (div a) x))^+2 = (N (partials L))^+2.
  rewrite eDiv subgraph_projected_contraction_mass_square (inner_norm_sqr ip) inner_self_coordinates.
  apply: eq_bigr=> i _; by rewrite ffunE.
have hA := real_seminorm_nonnegative (hVN j).1 (vv j (div a) x).
have hD0 := inner_norm_nonnegative ip (partials L).
apply/eqP; rewrite eq_le; apply/andP; split.
- by rewrite -(ler_sqr hA hD0) hE.
- by rewrite -(ler_sqr hD0 hA) hE.
Qed.

(** Source for [subgraph_morrey_regularized_boundary]:
    the smooth scalar regularisation on p. 488 in
    Federer 4.5.9 has the original weak gradient
    regularised by the same kernel, by 4.1.18,
    pp. 374–377. The Euclidean gradient norm is
    the mass of its boundary density. *)
Theorem subgraph_morrey_regularized_boundary (T : C hB n) (f : X -> R) (w : X -> V j) :
  @subgraph_current_restriction R h2 n T f ->
  @is_open_current_density_action R h2 n j Full hB Leb w (bd hB T) ->
  exists (u : X -> R) (L : X -> Hom X R^o) (b : X -> V j),
    norm_class_all_orders hN hS Full u /\
    is_norm_class_one_field N (fun t : R^o => `|t|) Full u L /\
    @subgraph_current_restriction R h2 n (@subgraph_smoothed_current R h2 n T e) u /\
    (forall x, is_measure_integral Leb
      (real_total_integrand (fun y => k (x-y)*f y)) (u x)%:E) /\
    (forall x (theta : A j), is_measure_integral Leb
      (real_total_integrand (fun y => k (x-y)*pairing (w y) theta))
      (pairing (b x) theta)%:E) /\
    norm_class_zero N (VN j) Full b /\
    (forall x, VN j (b x) = N (partials (L x))).
Proof.
move=> hT hBdry.
pose T0 := tr n hB hU T.
have hAct := @current_domain_transport_density_action R h2 n n Full Full
  hB hU (erefl Full) Leb (fun x => f x*:top) T
  ((subgraph_restriction_density_action T f).1 hT).
have [a [hA hAk]] := @subgraph_morrey_smoothed_kernel_action n T0
  (fun x => f x*:top) hAct.
have hBd := @current_domain_transport_density_action R h2 n j Full Full
  hB hU (erefl Full) Leb w (bd hB T) hBdry.
rewrite current_domain_transport_boundary in hBd.
have [b [hBsm hBk]] := @subgraph_morrey_smoothed_kernel_action j (bd hU T0) w hBd.
have hB' : b = -div a.
  apply: (@current_smooth_lebesgue_map_injective R h2 n j).
  rewrite -hBsm linearN -current_smooth_lebesgue_boundary -hA.
  exact: esym (@current_smoothing_boundary_commutation R h2 n j
    phi family hPhi hDilation e he T0).
pose u x := coord (vv n a x).
pose M := @smooth_global_first_differential R X (V n) N (VN n) hN (hVN n)
  (E n) (@current_vector_smooth_derivatives R h2 n Full hU n) a.
pose L x := hom_comp coord (M x).
have hAi := @smooth_global_first_differential_class_one R X (V n) N (VN n) hN (hVN n)
  (E n) (vv n) (hV n) (@current_vector_smooth_derivatives R h2 n Full hU n)
  (@current_vector_smooth_derivative_laws R h2 n Full hU n) a.
have hUi : is_norm_class_one_field N (fun t : R^o => `|t|) Full u L :=
  @norm_class_one_linear_postcompose R X (V n) R^o N (VN n) (fun t : R^o => `|t|)
    hN hS Full (vv n a) M coord hAi (@euclidean_top_scalar_bounded R h2 n).
exists u,L,(vv j b); split.
  move=> m; apply: (@norm_class_postcompose_linear R X (V n) R^o N (VN n)
    (fun t : R^o => `|t|) hN (hVN n) hS Full (vv n a) coord m).
    exact: euclidean_top_scalar_bounded.
  exact: (smooth_function_evaluation_smooth (hV n) a m).
split; first exact hUi.
split.
- apply/subgraph_restriction_density_action.
  apply: (@current_domain_transport_density_action R h2 n n Full Full hU hB
    (erefl Full) Leb (fun x => u x*:top) (smooth n T0 e)).
  have eU : (fun x => u x*:top) = vv n a.
    by apply: funext=> x; exact: esym (euclidean_top_scalar_reconstruction h2 (vv n a x)).
  by rewrite eU hA; exact: current_smooth_lebesgue_action.
split.
- move=> x.
  pose omega := omega_lambda h2 (@euclidean_coordinate_form R n) (Lambda_top n).
  have hOne : pairing top omega = 1.
    exact: (@top_dual_pair R h2 X n (@coordinate_basis R n)
      (@euclidean_coordinate_form R n) (@euclidean_coordinate_form_dual R n)).
  have h := hAk x omega.
  have eInt : (fun y => k (x-y)*pairing (f y*:top) omega) = (fun y => k (x-y)*f y).
    apply: funext=> y; rewrite (bilZl (@pairing_bilinear R X R^o n)) hOne.
    change (k (x-y) * (f y * 1) = k (x-y) * f y).
    by rewrite mulr1.
  have eVal : pairing (vv n a x) omega = u x.
    rewrite {1}(euclidean_top_scalar_reconstruction h2 (vv n a x))
      (bilZl (@pairing_bilinear R X R^o n)) hOne.
    change (coord (vv n a x) * 1 = coord (vv n a x)).
    by rewrite mulr1.
  by rewrite eInt eVal in h.
- split; first exact hBk.
  split.
    exact: (norm_class_continuous (smooth_function_evaluation_smooth (hV j) b 0%N)).
  move=> x.
  have hVb : vv j b x = - vv j (div a) x.
    rewrite hB'.
    change (smooth_function_values_hom (hV j) (-div a) x =
      -smooth_function_values_hom (hV j) (div a) x).
    by rewrite linearN.
  by rewrite hVb (real_seminorm_negate (hVN j).1) subgraph_morrey_smoothed_divergence_mass.
Qed.
End SubgraphMorreyRegularizationBoundary.
