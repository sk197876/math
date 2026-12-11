(** Giusti (2003), section 10.4, (10.61) and (10.63). The
    chosen solution gradients and weak Hessians are additive
    almost everywhere for addition of the volume loads. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateMetric EuclideanCoordinateTopology FiniteCoordinates Hom NormDifferentialUP RealNormUP NormMetric HilbertFormCompactness
  CoveringFamilyUP EllipticSystemForms CurrentMapDifferential FiniteNormMetricPolish
  MeasurableTotalBasic MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP ClassOneWeakHarmonic MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic Bilinear BilinearNegation.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryLocalWeakDerivativeUnique
  BoundaryWeakDerivativeAgreement BoundaryActualTraceErrors InteriorHomogeneousComparison.
From Giusti2003 Require Import DirichletBallPoissonData DirichletVolumeGradientLinearity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPoissonDataAdditive.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | `|x| < 1].
Local Notation mu := (measure_restrict Leb ball).
Local Notation hm := (measure_restrict_is_measure hLeb ball).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation AE P := (measure_almost_everywhere mu (P : set E)).
Local Notation ob := (@metric_open_ball R E).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Variable hB : forall x, ball x -> norm_domain_interior NX ball x.
Variables K H0 : R.
Local Notation D g := (@giusti_10_63_poisson_data R n k hB K H0 g).
Local Notation F := (@poisson_gradient R n k hB K H0).
Local Notation W := (@poisson_hessian R n k hB K H0).
Local Notation Col W0 := (fun i x => build (fun l j => W0 l i j x)).
Variables (g h : X -> Y).
Local Notation sum := (fun x => g x+h x).
Variables (Pg : D g) (Ph : D h) (Ps : D sum).

Theorem giusti_10_63_poisson_data_additive_gradient : M g -> M h -> M sum ->
  AE [set x : E | F Ps x = F Pg x+F Ph x].
Proof.
move=> hg hh hs.
pose J := [the finType of ('I_1 + bool)%type].
pose load (j : J) := match j with inl _ => sum | inr true => g | inr false => h end.
pose data (j : J) : D (load j) :=
  match j as t return D (load t) with inl _ => Ps | inr true => Pg | inr false => Ph end.
pose lambda (j : J) : R := if j is inl _ then 1 else -1.
have hSum (V : lmodType R) (a b c : V) :
  (\sum_(j : J) lambda j *: (match j with inl _ => a | inr true => b | inr false => c end)) = a-(b+c).
  by rewrite big_sumType /= big_ord_recl big_ord0 big_bool scale1r addr0 !scaleN1r opprD.
have hG j : M (fun x => -load j x).
  have hM : M (load j) by case: j=> [i|[]].
  have hSep := @finite_norm_metric_separable R Y (inner_norm hY) (inner_norm_real_norm hY)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  have hM0 := @measurable_total_constant R E YT mu hm 0.
  have hNeg := @giusti_10_5_actual_field_difference_measurable R E Y dotY hY mu hm hSep
    (fun _ => 0) (load j) hM0 hM.
  have e0 : (fun x => (0:Y)-load j x) = (fun x => -load j x) by apply: funext=> x; rewrite sub0r.
  by rewrite e0 in hNeg.
have hQ j : is_measure_integral mu
    (real_total_integrand (fun x => (inner_norm hY (-load j x))^+2)) (poisson_load_moment (data j))%:E.
  have e0 : (fun x => (inner_norm hY (-load j x))^+2) = (fun x => (inner_norm hY (load j x))^+2).
    by apply: funext=> x; rewrite inner_normN.
  by rewrite e0; exact: poisson_load_quadratic.
have hWeak j phi (hPhi : is_elliptic_system_test ball phi) := @poisson_equation R n k hB K H0 _ (data j) phi hPhi.
have hTest j phi (hPhi : is_elliptic_system_test ball phi) : exists z,
    is_measure_integral mu (real_total_integrand (fun x => @euclidean_hom_inner_product R m k
      (F (data j) x) (@current_map_differential R m k ball phi x))) z%:E /\
    is_measure_integral mu (real_total_integrand (fun x => dotY (-load j x) (phi x))) z%:E.
  have [z [hz hzg]] := @hWeak j phi hPhi.
  exists z; split; first exact hz.
  have e0 : (fun x => dotY (-load j x) (phi x)) = (fun x => -dotY (load j x) (phi x)).
    by apply: funext=> x; rewrite (bilNl (inner_bilinear hY)).
  by rewrite e0.
have hZero x : \sum_j lambda j *: (-load j x) = 0.
  have e0 j : -load j x = match j with inl _ => -(g x+h x) | inr true => -g x | inr false => -h x end.
    by case: j=> [i|[]].
  under eq_bigr do rewrite e0.
  rewrite hSum.
  change (-(g x+h x)-(-g x+-h x)=0).
  by rewrite (opprD (g x) (h x)) subrr.
have hAe := @giusti_10_61_volume_gradient_zero_combination R m k J ball
  (fun j => poisson_value (data j)) (fun j x => -load j x) (fun j => F (data j)) (fun j => poisson_test (data j))
  (fun j => poisson_value_moment (data j)) (fun j => poisson_gradient_moment (data j)) (fun j => poisson_load_moment (data j))
  (fun j => poisson_value_error (data j)) (fun j => poisson_gradient_error (data j)) lambda
  (fun j => poisson_value_quadratic (data j)) (fun j => poisson_gradient_quadratic (data j))
  (fun j => conj (hG j) (hQ j)) hTest (fun j => poisson_smooth_test (data j))
  (fun j => poisson_value_convergence (data j)) (fun j => poisson_gradient_convergence (data j))
  (fun j => poisson_convergence (data j)) hZero.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAe)=> x hx.
have e0 j : F (data j) x = match j with inl _ => F Ps x | inr true => F Pg x | inr false => F Ph x end.
  by case: j=> [i|[]].
change ((\sum_j lambda j *: F (data j) x)=0) in hx.
apply: subr0_eq.
rewrite -(@hSum H (F Ps x) (F Pg x) (F Ph x)).
by under eq_bigr do rewrite -e0.
Qed.

Theorem giusti_10_63_poisson_data_additive_hessian : M g -> M h -> M sum ->
  forall i, AE [set x : E | Col (W Ps) i x=Col (W Pg) i x+Col (W Ph) i x].
Proof.
move=> hg hh hs i.
have hGrad := giusti_10_63_poisson_data_additive_gradient hg hh hs.
have hBM : measure_measurable Leb ball.
  have e0 : ball=ob (0:E) 1.
    apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
  by rewrite e0; exact: elliptic_open_ball_measurable.
have hAe l j : AE [set x : E | W Ps l i j x=W Pg l i j x+W Ph l i j x].
  pose a := gt_one_coordinate_multiindex l.
  have hU := @weak_derivative_add R m ball hB 1%N a _ _ _ _
    (poisson_second_derivative Pg l i j).2 (poisson_second_derivative Ph l i j).2.
  have hP : AE [set x : E | F Pg x (e i) j+F Ph x (e i) j=F Ps x (e i) j].
    apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hGrad)=> x hx.
    change (F Ps x=F Pg x+F Ph x) in hx.
    change (F Pg x (e i) j+F Ph x (e i) j=F Ps x (e i) j).
    by rewrite hx hom_addE ffunE.
  have hRef : AE [set x : E | W Pg l i j x + W Ph l i j x = W Pg l i j x+W Ph l i j x].
    exact: (@measure_almost_everywhere_mono R E mu hm setT _ (fun x _ => erefl _) (measure_almost_everywhere_true hm)).
  have hD := @giusti_10_3_weak_derivative_almost_agreement R m ball hB hBM 1%N a _ _ _ _ hU hP hRef.
  exact: (@giusti_10_3_local_weak_derivative_unique R m ball hB hBM 1%N a _ _ _
    (poisson_second_derivative Ps l i j).2 hD).
have hAll := @measure_almost_everywhere_countable R E [the finType of ('I_m * 'I_k)%type] mu hm setT
  (fun v => [set x : E | W Ps v.1 i v.2 x=W Pg v.1 i v.2 x+W Ph v.1 i v.2 x])
  (finite_set_countable finite_finset) (fun v _ => hAe v.1 v.2).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAll)=> x hx.
have hExpand (P : H) (y : X) : P y = \sum_l y l *: P (e l).
  rewrite -{1}(@euclidean_coordinate_expansion R m y) (linear_sum (hom_as_linear P)).
  apply: eq_bigr=> l _.
  change (P (y l*:e l) = y l*:P (e l)).
  by rewrite (linZ (hom_linear P)).
apply: hom_ext=> y.
rewrite !hExpand.
apply: eq_bigr=> l _; congr (_ *: _).
apply/ffunP=> j.
have hEntry := hx (l,j) Logic.I.
change (W Ps l i j x=W Pg l i j x+W Ph l i j x) in hEntry.
by rewrite hom_addE ffunE !giusti_10_61_assembled_gradientE hEntry.
Qed.
End DirichletPoissonDataAdditive.
