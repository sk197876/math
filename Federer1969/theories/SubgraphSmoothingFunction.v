(** Federer (1969), 4.5.9, p. 488. The top-dimensional regularized
    current has the scalar density Phi_e * f. Evaluate its smooth
    multivector density on the unit coordinate volume form and use
    the translated kernel tests of 4.1.2. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP
  NormRegularity NormRegularityLinearMaps NormOpenDomainLaws InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant
  AlternatingForms AlternatingPairing CovectorProducts EuclideanCoordinateForms
  DualityBasis CurrentCoefficientNorms EuclideanTopScalarCoordinate
  CurrentSpaces CurrentVectorSpaces CurrentOpenDensityActionUP
  CurrentDomainTransport CurrentDomainTransportDensityAction
  SmoothFunctionSpaceUP CurrentDensityAction MultivectorDualSealed
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP
  SmoothingDilationSealed SmoothingDilationSmooth SmoothingDilationNonzeroRadius
  TranslatedKernelTestUP TranslatedKernelTestSealed CurrentSmoothingOperators
  CurrentSmoothingSmoothDensity NormalTopCoefficient SubgraphCurrentStatement
  SubgraphSmoothingEvenKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingFunction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation A := (A_m X R^o n).
Local Notation V := (exterior_power X n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation VN := (@current_vector_mass R h2 n n).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n n).
Local Notation AN := (@current_form_comass R h2 n n).
Local Notation hAN := (@current_form_comass_real_norm R h2 n n).
Local Notation hBase := (@normal_top_base_interior R n).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C h := (@current_space R h2 n setT h n).
Local Notation cv h := (@current_value R h2 n setT h n).
Local Notation tv h := (@current_test_value R h2 n setT h n).
Local Notation E := (@current_smooth_space R h2 n setT hFull n).
Local Notation ev := (@current_smooth_value R h2 n setT hFull n).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hFull n).
Local Notation vv := (@current_vector_smooth_value R h2 n setT hFull n).
Local Notation hV := (@current_vector_smooth_space_laws R h2 n setT hFull n).
Local Notation transport h h' := (@current_domain_transport R h2 n setT h
  setT (erefl setT) h' n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation top := (@normal_top_unit_vector R n).
Local Notation omega := (omega_lambda h2 (@euclidean_coordinate_form R n)
  (Lambda_top n)).
Local Notation coord := (@euclidean_top_scalar_coordinate R h2 n).
Local Notation Phi := (@subgraph_smoothing_even_kernel R n).
Local Notation hPhi := (@subgraph_smoothing_even_kernel_laws R n).
Local Notation dil := (@SmoothingDilation.value R n Phi).
Local Notation hDil := (@SmoothingDilation.laws R n Phi).
Local Notation Smooth := (@current_smoothing R h2 n n Phi dil hPhi hDil).

(** Source for [subgraph_smoothed_current]: the original regularized
    top current T_e of Federer 4.5.9, p. 488, and 4.1.18, p. 374,
    in the whole-space presentation used for T. Definition using the
    equality transport of 4.1.11, p. 366. *)
Definition subgraph_smoothed_current (T : C hBase) (e : R) : C hBase :=
  transport hFull hBase (Smooth (transport hBase hFull T) e).

(** Source for [subgraph_restriction_density_action]: the action of
    E^n restricted by f on p. 482 (Federer 4.5.9) is equivalently the
    density f times the top coordinate vector, as in 4.1.7, p. 356.
    Supporting lemma to pass between the two whole-space presentations. *)
Lemma subgraph_restriction_density_action (T : C hBase) (f : X -> R) :
  @subgraph_current_restriction R h2 n T f <->
  @is_open_current_density_action R h2 n n setT hBase Leb
    (fun x => f x *: top) T.
Proof.
have ePair psi : (fun x => pairing (f x *: top) (tv hBase psi x)) =
    (fun x => @normal_top_coefficient R h2 n psi x * f x).
  apply: funext => x.
  rewrite (linZ ((@pairing_bilinear R X R^o n).1 _)).
  rewrite /normal_top_coefficient MultivectorDual.laws.
  by rewrite mulrC.
split=> hT psi; have hI := hT psi.
  by rewrite ePair.
by rewrite ePair in hI.
Qed.

(** Source for [subgraph_smoothing_function_exists]: T_e equals
    E^n restricted by the smooth function Phi_e * f in Federer 4.5.9,
    p. 488. Its scalar convolution value uses the actual translated
    kernel test of 4.1.2, p. 347, with the reflection removed by
    Phi_e(-z) = Phi_e(z). Direct formalisation. *)
Lemma subgraph_smoothing_function_exists (T : C hBase) (f : X -> R)
    (e : R) :
  0 < e -> @subgraph_current_restriction R h2 n T f ->
  exists fe : X -> R,
    [/\ norm_class_all_orders hNX hNA setT fe,
      @subgraph_current_restriction R h2 n (subgraph_smoothed_current T e) fe &
      forall x, is_measure_integral Leb
        (real_total_integrand (fun y => dil e (x - y) * f y)) (fe x)%:E].
Proof.
move=> he hT.
pose Tfull := transport hBase hFull T.
have hSource := @current_domain_transport_density_action R h2 n n
  setT setT hBase hFull (erefl setT) Leb (fun x => f x *: top) T
  ((subgraph_restriction_density_action T f).1 hT).
have [xi [hXi hKernel]] := @current_smoothing_smooth_density_exists
  R h2 n n Phi dil hPhi hDil e he Tfull.
pose fe := fun x => coord (vv xi x).
have hPair (v : V) a : pairing v a = coord v * pairing top a.
  have h := congr1 (fun z => pairing z a)
    (euclidean_top_scalar_reconstruction h2 v).
  by rewrite (linZ ((@pairing_bilinear R X R^o n).1 _)) in h.
exists fe; split.
- move=> k; apply: (@norm_class_postcompose_linear R X V R^o NX VN NA
    hNX hVN hNA setT (vv xi) coord k).
    exact: euclidean_top_scalar_bounded.
  exact: (smooth_function_evaluation_smooth hV xi k).
- apply/subgraph_restriction_density_action.
  apply: (@current_domain_transport_density_action R h2 n n
    setT setT hFull hBase (erefl setT) Leb (fun x => fe x *: top)
    (Smooth Tfull e)).
  have eField : (fun x => fe x *: top) = vv xi.
    apply: funext => x.
    exact: esym (euclidean_top_scalar_reconstruction h2 (vv xi x)).
  rewrite eField; exact: hXi.
- move=> x.
  have hOne : pairing top omega = 1.
    exact: (@top_dual_pair R h2 X n (@coordinate_basis R n)
      (@euclidean_coordinate_form R n) (@euclidean_coordinate_form_dual R n)).
  pose hSmooth := @smoothing_dilation_smooth R n Phi hPhi dil hDil e he.
  pose hOff := @smoothing_dilation_zero_beyond_radius R n Phi dil hPhi hDil
    e he.
  pose B := @TranslatedKernelTest.value R n A AN hAN E ev hE
    (dil e) hSmooth e hOff.
  have eKernel : fe x = cv hFull Tfull (B x omega).
    rewrite /fe -hKernel.
    by rewrite hPair hOne mulr1.
  have hTest y : tv hFull (B x omega) y = dil e (y - x) *: omega.
    exact: (@TranslatedKernelTest.laws R n A AN hAN E ev hE
      (dil e) hSmooth e hOff x omega y).
  have hI := hSource (B x omega).
  have ePair : (fun y => pairing (f y *: top) (tv hFull (B x omega) y)) =
      (fun y => dil e (x - y) * f y).
    apply: funext => y.
    rewrite hTest (linZ ((@pairing_bilinear R X R^o n).1 _))
      (linZ ((@pairing_bilinear R X R^o n).2 _)) hOne.
    change (f y * (dil e (y - x) * 1) = dil e (x - y) * f y).
    rewrite mulr1 mulrC.
    have -> : y - x = -(x - y) by rewrite opprB.
    by rewrite (subgraph_smoothing_dilation_even hDil he).
  by rewrite ePair -eKernel in hI.
Qed.

End SubgraphSmoothingFunction.
