(** Giusti (2003), Theorem 10.3, p. 353, (10.10).
    The flux terms containing a tangential direction can be
    differentiated using (10.11). A mixed partial uses the
    same field in either differentiation order. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanRankOneInner EuclideanHomInnerCharts SphereIntegralParametric
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostEquality MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP MeasurableAlmostModification MeasureLpAlmostEquality
  TotalScalarLpUP TotalScalarLpClosure TotalScalarArithmetic TotalScalarCutoff SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator
  EllipticEnergyComparison.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevMixedWeakDerivative SobolevLipschitzProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMixedFluxProduct.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation v := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R n.+1 k (e i) (v j)).
Local Notation norm := (symmetric_operator_norm GH.1 NS).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation LP := (total_scalar_lp mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Variables (u : X -> Y) (G : X -> H) (V : 'I_n -> 'I_n.+1 -> 'I_k -> X -> R).
Variable A : X -> S_m H R^o 2.
Local Notation a i j l b := (fun x : X => elliptic_coefficient (A x) i j l b).
Local Notation g l b := (fun x : X => G x (e l) b).
Local Notation g0 b := (fun x : X => u x b).

Definition giusti_10_3_known_second_partial (i l : 'I_n.+1) (b : 'I_k) : X -> R :=
  match unlift ord0 i with
  | Some s => V s l b
  | None =>
    match unlift ord0 l with
    | Some s => V s i b
    | None => fun _ => 0
    end
  end.

Local Lemma giusti_10_3_coordinate_coefficient_bound (P : S_m H R^o 2) M i j l b :
  (norm P <= M%:E)%E -> `|elliptic_coefficient P i j l b| <= M.
Proof.
move=> hP.
have h := @elliptic_form_value_bound R H NH GH P M hP (r1 i j) (r1 l b).
rewrite !rank_one_norm !coordinate_basis_inner_norm !mul1r !mulr1 in h.
exact h.
Qed.

Local Lemma giusti_10_3_coordinate_coefficient_lipschitz L i j l b x y :
  (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E ->
  `|a i j l b x-a i j l b y| <= L*NX (x-y).
Proof.
move=> hVar.
have h := @giusti_10_3_coordinate_coefficient_bound (A x-A y) (L*NX (x-y)) i j l b hVar.
by rewrite /elliptic_coefficient elliptic_form_value_sub in h.
Qed.

Theorem giusti_10_3_flux_term_lp (M L : R) :
  0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x y, U x -> U y -> (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  forall i j l b, LP (g l b) -> LP (fun x => a i j l b x*g l b x).
Proof.
move=> hM hL hA hVar i j l b hG.
have hBound x (hx : U x) : `|a i j l b x| <= M.
  exact: (@giusti_10_3_coordinate_coefficient_bound (A x) M i j l b (hA x hx)).
have hLip x y (hx : U x) (hy : U y) : `|a i j l b x-a i j l b y| <= L*NX (x-y).
  exact: (@giusti_10_3_coordinate_coefficient_lipschitz L i j l b x y (hVar _ _ hx hy)).
have [d [hCoeff _]] := @gt_7_3_lipschitz_classical_first_weak_derivative R n.+1 U hU hUM i
  (a i j l b) p mass M L hp hMass0 hMass hM hL hBound hLip.
pose hLeb := @euclidean_lebesgue_is_measure R n.+1.
pose hMu := measure_restrict_is_measure hLeb (U : set T).
pose f x := a i j l b x*g l b x.
pose f0 := total_scalar_cutoff U f.
have hMeas := @measurable_total_scalar_product R T mu hMu _ _ hCoeff.2.1 hG.2.1.
have hEq : measure_almost_equal mu (total_scalar_function f) (total_scalar_function f0).
  apply: (@measure_almost_equal_total R T _ mu f f0).2.
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U)).
  move=> x hx; change (f x = f0 x).
  by rewrite /f0 total_scalar_cutoff_on.
have hM0 := @measurable_function_almost_equal R T _ mu hMu _ _ hMeas hEq.
have hDom := @total_scalar_lp_scale R T mu hMu p%:E M _ hG.
have hF0 : LP f0.
  apply: (@total_scalar_lp_domination R T mu hMu p%:E _ _ hDom hM0)=> x.
  case: (pselect (U x))=> hx; last by rewrite /f0 total_scalar_cutoff_off // normr0 normr_ge0.
  rewrite /f0 total_scalar_cutoff_on // /f !normrM (ger0_norm hM).
  exact: (ler_wpM2r (normr_ge0 _) (@hBound x hx)).
apply: (@total_scalar_lp_finite_equivalence R T mu hMu p _).2.
apply: (@measure_lp_function_almost_equal R T R^o NS (scalar_absolute_value_norm R) mu hMu p _ _
  ((@total_scalar_lp_finite_equivalence R T mu hMu p _).1 hF0)).
exact: (@measure_almost_equal_sym R T _ mu _ _ hEq).
Qed.

Theorem giusti_10_10_flux_product (M L : R) :
  0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x y, U x -> U y -> (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  forall i j l b w, LP (g l b) -> LP w -> Weak i (g l b) w ->
  exists d : X -> R^o,
    (forall x, `|d x| <= L) /\
    measure_almost_everywhere mu [set x : T | U x /\ exists D,
      has_norm_differential NX NS U (a i j l b) x D /\ d x = D (e i)] /\
    LP (fun x => a i j l b x*g l b x) /\
    LP (fun x => a i j l b x*w x+d x*g l b x) /\
    Weak i (fun x => a i j l b x*g l b x)
      (fun x => a i j l b x*w x+d x*g l b x).
Proof.
move=> hM hL hA hVar i j l b w hG hW hWeak.
have hBound x (hx : U x) : `|a i j l b x| <= M.
  exact: (@giusti_10_3_coordinate_coefficient_bound (A x) M i j l b (hA x hx)).
have hLip x y (hx : U x) (hy : U y) : `|a i j l b x-a i j l b y| <= L*NX (x-y).
  exact: (@giusti_10_3_coordinate_coefficient_lipschitz L i j l b x y (hVar _ _ hx hy)).
have [d [_ [hD [hAE hProd]]]] := @gt_7_18_weak_lipschitz_coefficient_product R n.+1 U hU hUM i
  (a i j l b) M L hM hL hBound hLip.
exists d; split=> //; split=> //.
exact: (hProd _ _ _ _ hp hMass0 hMass hG hW hWeak).
Qed.

Theorem giusti_10_3_mixed_flux_product (M L : R) :
  0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x y, U x -> U y -> (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  (forall l b, LP (g l b) /\ Weak l (g0 b) (g l b)) ->
  (forall s l b, LP (V s l b) /\ Weak (lift ord0 s) (g l b) (V s l b)) ->
  forall i j l b, i <> ord0 \/ l <> ord0 ->
  exists d : X -> R^o,
    (forall x, `|d x| <= L) /\
    measure_almost_everywhere mu [set x : T | U x /\ exists D,
      has_norm_differential NX NS U (a i j l b) x D /\ d x = D (e i)] /\
    LP (fun x => a i j l b x*g l b x) /\
    LP (fun x => a i j l b x*giusti_10_3_known_second_partial i l b x+d x*g l b x) /\
    Weak i (fun x => a i j l b x*g l b x)
      (fun x => a i j l b x*giusti_10_3_known_second_partial i l b x+d x*g l b x).
Proof.
move=> hM hL hA hVar hFirst hTang i j l b hMixed.
have hW : LP (giusti_10_3_known_second_partial i l b) /\
    Weak i (g l b) (giusti_10_3_known_second_partial i l b).
  case: (unliftP ord0 i) hMixed=> [s ->|->] hMixed.
  - by rewrite /giusti_10_3_known_second_partial liftK; exact: hTang.
  case: (unliftP ord0 l) hMixed=> [s ->|->] hMixed.
  - rewrite /giusti_10_3_known_second_partial unlift_none liftK.
    split; first exact: (hTang s ord0 b).1.
    exact: (@gt_7_3_mixed_coordinate_weak_derivative R n.+1 U hU ord0 (lift ord0 s)
      (g0 b) (g ord0 b) (g (lift ord0 s) b) (V s ord0 b)
      (hFirst ord0 b).2 (hFirst (lift ord0 s) b).2 (hTang s ord0 b).2).
  by case: hMixed=> h; exfalso; apply: h.
exact: (@giusti_10_10_flux_product M L hM hL hA hVar i j l b
  (giusti_10_3_known_second_partial i l b) (hFirst l b).1 hW.1 hW.2).
Qed.
End BoundaryMixedFluxProduct.
