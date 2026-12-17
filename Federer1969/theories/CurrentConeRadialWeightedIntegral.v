(** Federer (1969), 4.3.14, pp. 453–454. The reconstructed
    current has the displayed signed inverse-radius integral on
    every compact test, including tests through the origin. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom HomogeneousHom BoundedHom TensorUP Bilinear
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness GradedComponents
  ExteriorAlgebra ExteriorGrading ExteriorPowers ExteriorHomogeneousProducts
  ExteriorMaps ExteriorNormNaturality ExteriorDegreeOneNorm ExteriorAnticommutativity
  AlternatingForms AlternatingSum HomogeneousSum AlternatingPairing AlternatingDual PairingLinear
  EuclideanOneCoordinate EuclideanLebesgueDimensions
  CurrentSpaces CurrentWholeSupportClosed CurrentIntegrationCriterion CurrentDilation
  CurrentCompactMapProper CurrentCompactPushforwardAlgebra CurrentProperPullbackTests
  CurrentPushforwardUP CurrentPushforwardSealed CurrentMapDifferential
  CurrentVectorSpaces CurrentVectorProduct CurrentTestVectorInterior CurrentVectorFormInterior CurrentInteriorPairing
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation SmoothFormPullbackSealed SmoothFormPullbackUP
  MeasureUP MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralAgreement
  CurrentConeRadialProduct CurrentConeRadialProductAction CurrentConeRadialProductTime CurrentConeRadialPosition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialWeightedIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hN p := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation spt j := (@current_support R h2 n (U n) (hU n) j).
Local Notation DT j := (@current_test_space R h2 n (U n) (hU n) j).
Local Notation ES j := (@current_smooth_space R h2 n (U n) (hU n) j).
Local Notation cv j := (@current_value R h2 n (U n) (hU n) j).
Local Notation tv j := (@current_test_value R h2 n (U n) (hU n) j).
Local Notation ev j := (@current_smooth_value R h2 n (U n) (hU n) j).
Local Notation hE j := (@current_smooth_space_laws R h2 n (U n) (hU n) j).
Local Notation inc j := (smooth_test_inclusion (hE j)).
Local Notation d := (1+k)%N.
Local Notation S := [set x : XT n | N n x = 1].
Local Notation time := (@euclidean_one_project R).
Local Notation Pos := [set y : X 1 | 0 < time y].
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation Wedge := (@current_cone_position_product R h2 n k).
Local Notation Field := (@current_cone_position R h2 n).
Local Notation Dil Q hQc t := (@current_compact_map_pushforward R h2 n n (U n) (U n)
  (hU n) (hU n) (@current_dilation_map R n t) (@current_dilation_image R n t)
  (@current_dilation_smooth R n t) d Q hQc).

(** Federer (1969), 4.3.14, p. 453. The position field equals
    the radial gradient at every point of the sphere. The compact
    image of its wedge is the one in the original integral. *)
Lemma current_cone_radial_position_product_compact (Q : C k)
    (hQc : @compact (XT n) (spt k Q)) :
  @compact (XT n) (spt d (Wedge Q)).
Proof.
exact: (@subclosed_compact (XT n) _ _ (@current_whole_support_closed R h2 n d (hU n) (Wedge Q))
  hQc (@current_cone_position_product_support R h2 n k Q)).
Qed.

(** Federer (1969), 4.3.14, pp. 453–454, and 1.5.1, pp. 21–22.
    In the product calculation [x] precedes the spatial vector.
    The wedge puts [x] at the end and dilation multiplies that
    factor by [t], giving [(-1)^k/t] in the time integral. *)
Lemma current_cone_radial_product_weighted_integral (Q : C k)
    (hQ : spt k Q `<=` S) (hQc : @compact (XT n) (spt k Q))
    (hR : @is_integration_representable_current R h2 n k (U n) (hU n) Q)
    (phi : DT d) :
  is_measure_subset_integral Leb Pos
    (real_total_integrand (fun y => ((-1)^+k / time y) *
      cv d (Dil (Wedge Q) (current_cone_radial_position_product_compact hQc) (time y)) phi))
    (cv d (@current_cone_radial_product R h2 n k Q hQ) phi)%:E.
Proof.
have [theta [hInt hTheta]] := @current_cone_radial_product_parameter_integral R h2 n k Q hQ phi.
apply: (@real_subset_integral_agreement R (X 1) Leb Pos
  (fun y=>cv k Q (@current_cone_time_parameter_test R h2 n k y theta)) _ _ _ hInt).
move=> y hy.
pose t := time y.
pose c := (-1:R)^+k.
pose F := @current_dilation_map R n t.
pose hF := @current_dilation_smooth R n t.
pose im := @current_dilation_image R n t.
pose hQProp := @current_dilation_proper R h2 n k t hy Q.
pose hW := current_cone_radial_position_product_compact hQc.
pose hP := @current_compact_map_proper R h2 n n d (U n) (U n) (hU n) (Wedge Q) F im
  (norm_class_continuous (hF 0%N)) hW.
have [K hK] := smooth_test_support_bound (hE d) phi.
have [Kop [_ [W [hOpen [hWQ [hWU hRepl]]]]]] := @current_proper_pullback_tests R h2 n n d k
  (U n) (U n) (hU n) (hU n) Q F im hF hQProp K.
pose chi := Kop (inc d phi).
have hChi : @is_current_pullback_test_replacement R h2 n n d (U n) (U n) (hU n) (hU n)
    (Wedge Q) F im hF phi chi.
  exists W; split; first exact hOpen.
  split; first exact: (subset_trans (@current_cone_position_product_support R h2 n k Q) hWQ).
  split; first exact hWU.
  exact: (hRepl _ hK).
rewrite (@CurrentPushforward.laws R h2 n n d (U n) (U n) (hU n) (hU n)
  (Wedge Q) F im hF hP phi chi hChi)
  current_vector_product_evaluation.
apply: (@current_cone_test_pairing_on_support R h2 n k Q hR).
move=> x xi hx.
pose X1 := exterior_first_inclusion (X n) x.
rewrite (hTheta y x xi hy hx)
  (@current_test_vector_interior_values R h2 n 1%N k (U n) (hU n) Field chi x Logic.I)
  current_cone_position_values.
have hPair j (w : exterior_power (X n) j) (b : A_m (X n) R^o j) :
    pairing w b = form_include b (component_val w).
  by rewrite /form_include homogeneous_includeE pairing_form_homogeneous.
have hRight (b : A_m (X n) R^o d) :
    pairing xi (current_vector_form_interior X1 b) = c * pairing (exterior_product X1 xi) b.
  rewrite !hPair current_vector_form_interior_include exterior_productE.
  have hSwap := @exterior_anticommutative R (X n) k 1
    (component_val xi) (component_val X1) (component_homogeneous xi) (component_homogeneous X1).
  by rewrite hSwap muln1 linearZ.
rewrite hRight (hRepl (inc d phi) hK x (hWQ x hx)).
pose L := @current_map_differential R n n (U n) F x.
rewrite (@smooth_form_pullback_values R n n d (U n) (U n) (ES d) (ES d)
  (ev d) (ev d) F _
  (@SmoothFormPullback.laws R h2 n n d (U n) (U n) (hU n) (hU n) F im hF)
  (inc d phi) x L Logic.I (@current_map_differential_actual R n n (U n) F hF x Logic.I)).
rewrite A_m_dual_pairing /L /F current_dilation_differential exterior_power_map_product /X1
  exterior_map_first_inclusion hom_as_linearE -/(@current_dilation_map R n t x) !current_dilation_mapE.
rewrite linearZ (bilZl (@exterior_product_bilinear R (X n) 1 k)) -!pairing_leftE linearZ !pairing_leftE.
have hc : c * c = 1 by rewrite /c -signr_odd; case: odd; rewrite ?expr1 ?expr0 ?mulrNN mulr1.
have ht0 : t!=0 by rewrite /t (gt_eqF hy).
have hFactor (a : R) : c/t*(c*(t*a)) = a.
  have e : c/t*(c*(t*a)) = (c*c)*(t*t^-1)*a by ring.
  by rewrite e hc mulfV ?ht0 // !mul1r.
exact: (esym (hFactor _)).
Qed.
End CurrentConeRadialWeightedIntegral.
