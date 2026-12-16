(** MK2, Lemma 7.6. Testing the comparison with the zero
    solution gives the factor four for the gradient of the minimizer. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP InnerProductUP Bilinear MeasureIntegralGraphEquivalence MeasureUP MeasureSubsetIntegral MeasureRestriction MeasureIntegralUP
  PartialFunctionUP MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP
  LatticeL1ApproximationLaws RestrictedIntegralIdentity RealSubsetIntegralGraph
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP Distributions.
From MK2 Require Import VectorSobolevTrace EllipticOperators.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientBound.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (U : set X) (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation NF F := (N (fun x : T => NH (F x))).
Local Notation W := (@mk2_6_2_vector_w1p R m k U hU 2).
Local Notation Trace := (@mk2_6_16_vector_w1p_zero_trace R m k U hU 2).
Local Notation Act := (@mk2_6_2_L_action R m k U hU U).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).

Lemma mk2_7_6_dirichlet_zero_competitor (dG : H -> Hom H R^o) :
  dG 0 = 0 -> W (fun _ => 0) (fun _ => 0) /\ Act dG (fun _ => 0) 0.
Proof.
move=> hDG0.
have hZeroLp : L (fun _ : T => 0) := @total_scalar_lp_zero R T mu hm (2:R)%:E
  ltac:(by rewrite lee_fin ler1n).
have hZeroS : W (fun _ => 0) (fun _ => 0).
  split; first exact: (@measurable_total_constant R T TY mu hm 0).
  split; first exact: (@measurable_total_constant R T TH mu hm 0).
  split.
  - have h : (fun _ : T => NY (0:Y)) = (fun _ : T => 0) by rewrite inner_norm0.
    by rewrite h.
  split.
  - have h : (fun _ : T => NH (0:H)) = (fun _ : T => 0) by rewrite inner_norm0.
    by rewrite h.
  move=> i theta; exists 0; rewrite oppr0.
  have hz := @real_total_zero_integral R T mu hm.
  split; apply: (measure_integral_graph_equivalent _ hz)=> x z.
  - by rewrite !real_total_integrand_graph (bil0l (inner_bilinear hY)).
  by rewrite !real_total_integrand_graph hom_zeroE (bil0l (inner_bilinear hY)).
have hZeroA : Act dG (fun _ => 0) 0.
  move=> theta.
  have hVal : value (0:DD) theta=0.
    change (hom_as_linear (hom_as_linear value 0) theta=0).
    by rewrite linear0 hom_as_linearE hom_zeroE.
  rewrite hVal oppr0.
  apply: (@real_subset_integral_total R T Leb (U `&` U) _ (fun _ => 0) 0%E _ _).2.
  - by move=> x hx; rewrite hDG0 hom_zeroE.
  - by move=> x hx.
  exact: (@real_total_zero_integral R T Leb hLeb).
by split.
Qed.

Lemma mk2_7_6_dirichlet_zero_comparison (F Fg : X -> H) (dG : H -> Hom H R^o) :
  dG 0 = 0 ->
  (forall (w : X -> Y) (Fw : X -> H), W w Fw -> Act dG Fw 0 ->
    NF (fun x => F x-Fg x) <= 3*NF (fun x => Fg x-Fw x)) ->
  NF (fun x => F x-Fg x) <= 3*NF Fg.
Proof.
move=> hDG0 hComp.
have [hZeroS hZeroA] := mk2_7_6_dirichlet_zero_competitor hDG0.
have hB := hComp (fun _ => 0) (fun _ => 0) hZeroS hZeroA.
have hR : (fun x : T => NH (Fg x-0)) = (fun x : T => NH (Fg x)) by apply: funext=> x; rewrite subr0.
by rewrite hR in hB.
Qed.

Theorem mk2_7_6_dirichlet_gradient_factor_four (g u : X -> Y)
    (F Fg : X -> H) (dG : H -> Hom H R^o) :
  dG 0 = 0 -> W g Fg -> W u F ->
  Trace (fun x => u x-g x) (fun x => F x-Fg x) ->
  (forall (w : X -> Y) (Fw : X -> H), W w Fw -> Act dG Fw 0 ->
    NF (fun x => F x-Fg x) <= 3*NF (fun x => Fg x-Fw x)) ->
  NF F <= 4*NF Fg.
Proof.
move=> hDG0 hg hu hTrace hComp.
have hB := mk2_7_6_dirichlet_zero_comparison hDG0 hComp.
have hDiff := hTrace.1.2.2.2.1.
have hFg := hg.2.2.2.1.
have hSum := @total_scalar_lp_add R T mu hm (2:R)%:E _ _ hDiff hFg.
have hT := function_seminorm_triangle (@finite_total_scalar_lp_norm_laws R T mu hm (2:R)%:E) hDiff hFg.
have hLe : NF F <= N (fun x : T => NH (F x-Fg x)+NH (Fg x)).
  apply: (@finite_total_scalar_lp_norm_order R T mu hm (2:R)%:E _ _ hu.2.2.2.1 hSum)=> x.
  rewrite !ger0_norm ?inner_norm_nonnegative ?addr_ge0 ?inner_norm_nonnegative //.
  have h := inner_norm_triangle hH (F x-Fg x) (Fg x).
  by rewrite subrK in h.
apply: le_trans hLe (le_trans hT _).
lra.
Qed.
End DirichletGradientBound.
