(** Menne (2013), Theorem 3.2, p. 722. Insert the actual
    gradient limit in the quadratic space used for the zero-trace
    Dirichlet class. Giusti's field quotient retains the original
    weak-coordinate representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates Hom InnerNorm InnerMetric HilbertFormCompactness ClassOneWeakHarmonic
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP ModuleQuotient SubspaceCarrier
  RealNormUP NormMetric EllipticL2 MeasurableNormedFunctionUP
  MeasureLpNorm MeasureLpPowerIntegral MeasureIntegralGraphEquivalence
  PartialNormPower PartialFunctionPostcomposition MeasurableNormSuperlevels
  MeasurableGraphEquivalence TotalScalarMeasurability TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpFiniteSeminorm RealPower RealPowerContinuity.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct BoundaryScalarProjectionMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientCoordinateMoments.
Variables (R : realType) (X : choiceType) (m k : nat).
Local Notation V := (R_n R m).
Local Notation H := (Hom V (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation ex := (@coordinate_basis R m).
Local Notation entry F ij := (F (ex ij.1) ij.2).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X->R^o) _).
Local Notation S := (@giusti_ltwo_subspace R X mu hm).
Local Notation W := (subspace_space S).
Local Notation value := (@subspace_val R F S).
Local Notation project := (@giusti_ltwo_field_projection R X I mu hm).
Local Notation Q := (@module_quotient R W (@giusti_ltwo_null_subspace R X mu hm)).
Local Notation dQ := (@giusti_ltwo_quotient_pairing R X mu hm).
Local Notation hF := (@giusti_product_inner_product R Q I dQ
  (@giusti_ltwo_quotient_inner_product R X mu hm)).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : X -> HT))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Local Lemma gradient_coordinate_bound (A : H) (ij : I) : `|entry A ij| <= NH A.
Proof.
case: ij=> i j.
rewrite -(ler_sqr (normr_ge0 _) (inner_norm_nonnegative hH _)) -normrX
  (ger0_norm (sqr_ge0 _)) elliptic_hom_norm_square.
rewrite (bigD1 i) //=.
apply: le_trans _ (ler_wpDr _ (lexx _)).
- rewrite (bigD1 j) //=.
  by apply: ler_wpDr; [apply: sumr_ge0=> l _; exact: sqr_ge0 | exact: lexx].
by apply: sumr_ge0=> l _; apply: sumr_ge0=> t _; exact: sqr_ge0.
Qed.

Theorem menne_3_2_quadratic_gradient_coordinate_representatives (A : X -> H) b :
  M A -> Int (fun x => (NH (A x))^+2) b ->
  exists v : {ffun I -> W}, forall (ij : I) x, value (v ij) x = entry (A x) ij.
Proof.
move=> hA hb.
have hLp (ij : I) : S (fun x => entry (A x) ij).
  pose p (Z : H) := entry Z ij.
  have hP : linear p.
    move=> a v w; by rewrite /p hom_addE hom_scaleE !ffunE.
  have hB := @giusti_10_3_scalar_projection_square R X H dot hH mu hm p hP
    (fun z => gradient_coordinate_bound z ij) A b hA hb.
  have [_ [_ [_ hL]]] := hB.
  exact hL.
pose v := [ffun ij => @subspace_lift R F S (fun x => entry (A x) ij) (hLp ij)].
by exists v=> ij x; rewrite /v ffunE subspace_liftE.
Qed.

Theorem menne_3_2_quadratic_gradient_projection_distance
    (A B : X -> H) (a b : {ffun I -> W}) c :
  (forall (ij : I) x, value (a ij) x=entry (A x) ij) ->
  (forall (ij : I) x, value (b ij) x=entry (B x) ij) ->
  Int (fun x => (NH (A x-B x))^+2) c ->
  inner_norm hF (project a-project b) = Num.sqrt c.
Proof.
move=> ha hb hc.
have ep : project (a-b)=project a-project b.
  apply/ffunP=> ij.
  by rewrite /project !ffunE linearB.
have h := @giusti_ltwo_field_norm_integral R X I mu hm (a-b).
have e : (fun x => \sum_(ij : I) (value ((a-b) ij) x)^+2) =
    (fun x => (NH (A x-B x))^+2).
  apply: funext=> x.
  rewrite elliptic_hom_norm_square pair_bigA.
  apply: eq_bigr=> [[i j]] _.
  rewrite !ffunE linearB.
  change ((value (a (i,j)) x-value (b (i,j)) x)^+2 =
    ((A x) (ex i) j-(B x) (ex i) j)^+2).
  by rewrite ha hb.
rewrite e ep in h.
have hc0 := EFin_inj (measure_integral_unique h hc).
have he := congr1 Num.sqrt hc0.
by rewrite sqrtr_sqr ger0_norm ?inner_norm_nonnegative in he.
Qed.
Theorem menne_3_2_gradient_lp_coordinates (A : X -> H) p a :
  1 <= p -> M A ->
  measure_lp_norm mu NH p (partial_function_total
    (A : X -> real_norm_metric_space (inner_norm_real_norm hH)))=a%:E ->
  total_scalar_lp mu p%:E (fun x => NH (A x)) /\
  finite_total_scalar_lp_norm mu p%:E (fun x => NH (A x))=a /\
  forall ij : I, total_scalar_lp mu p%:E (fun x => entry (A x) ij).
Proof.
move=> hp hA hNorm.
pose G := inner_norm_real_norm hH.
pose T := real_norm_metric_space G.
pose F := partial_function_total (A : X -> T).
have hM := @elliptic_inner_norm_measurable R X mu H dot hH _ hm hA.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have ha : 0 <= a.
  move: (@measure_lp_norm_nonnegative R X H NH G mu p F hm hp hM).
  by rewrite /F hNorm lee_fin.
have hPow := @measure_power_integral_from_finite_lp_norm R X H NH G mu hm p a F hp hM hNorm.
pose f x := NH (A x).
have hF : Int (fun x => real_power `|f x| p) (real_power a p).
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hPow)=> x y.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  rewrite /f (ger0_norm (inner_norm_nonnegative hH _)).
  split.
  - by move=> [v [hv hy]]; change (A x=v) in hv; rewrite -hv in hy.
  by move=> hy; exists (A x : T).
have hMf : is_measure_measurable_function mu (total_scalar_function f).
  apply: (@real_total_scalar_measurable R X mu hm).
  have h := @measurable_norm_function R X H NH G mu hm F hM.
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  change ((exists v : T, A x=v /\ NH v=z) <-> f x=z).
  by split; [move=> [v [<- hv]]|move=> hz; exists (A x : T)].
have [hLp hLpN] := @gt_scalar_lp_of_power R X mu hm p f (real_power a p) hp
  (real_power_nonnegative _ _) hMf hF.
split; first exact hLp.
split; first by rewrite hLpN real_power_root_cancel.
move=> ij.
pose c (W : H) := entry W ij.
have hc : linear c by move=> t u v; rewrite /c hom_addE hom_scaleE !ffunE.
have hCoord := @giusti_10_3_scalar_projection_measurable R X H dot hH mu hm c hc
  (fun W => gradient_coordinate_bound W ij) A hA.
apply: (@total_scalar_lp_domination R X mu hm p%:E _ _ hLp hCoord)=> x.
change (`|entry (A x) ij| <= `|NH (A x)|).
rewrite (ger0_norm (inner_norm_nonnegative hH _)).
exact: (gradient_coordinate_bound (A x) ij).
Qed.
End GradientCoordinateMoments.
