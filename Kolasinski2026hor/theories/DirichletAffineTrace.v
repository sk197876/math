(** MK2, Lemma 6.11, p. 18. The affine pullback preserves
    the zero-trace first Sobolev space and transports the
    compact approximation in the full first Sobolev norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  Distributions CurrentMapDifferential EllipticSystemForms EllipticL2
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureAlmostEquality SummableRealFunctionUP
  MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic BorelFunctionBasic
  RealMetricBackground NormMetricScaleContinuity TotalScalarLpUP TotalScalarLpClosure TotalScalarLpAlmostEquality
  TotalScalarLpFiniteSeminorm MeasureLpAlmostEquality FunctionLatticeSeminormUP.
From MK2 Require Import VectorSobolevTrace.
From MK2 Require Import DirichletSignedWeakEquation DirichletLaplaceTransfer DirichletAffineTestTransport
  DirichletAffineVolumeTransport DirichletAffineLone DirichletAffineWeakGradient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAffineTrace.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@mk2_6_11_ball_coordinate R m a r).
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-a)<r].
Hypotheses (hB : forall x, B x -> norm_domain_interior NX B x)
  (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation DT W hW := (@distribution_test_space R X Y NX NY GX GY W hW).
Local Notation tv W hW := (@distribution_test_value R X Y NX NY GX GY W hW).
Local Notation D W phi := (@current_map_differential R m k W phi).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation c := ((r^+m)^-1).
Local Notation L W := (total_scalar_lp (mu W) 1%:E).
Local Notation N W := (finite_total_scalar_lp_norm (mu W) 1%:E).
Local Notation M W T u := (is_measure_measurable_function (mu W) (partial_function_total (u : E -> T))).
Local Notation Sc F := (fun x => r*:F (f x)).

Local Lemma pull_lone (g : E -> R) : L U g -> L B (fun x => g (f x)) /\ N B (fun x => g (f x))=c*N U g.
Proof. exact: (@mk2_6_11_lone_ball_coordinate R m a r hr g). Qed.

Local Lemma scale_pull_lone (g : E -> R) : L U g -> L B (fun x => r*g (f x)) /\ N B (fun x => r*g (f x))=(r*c)*N U g.
Proof.
move=> hg.
have [hLp hN] := pull_lone hg.
split; first exact: (@total_scalar_lp_scale R E (mu B) (hm B) 1%:E r _ hLp).
rewrite (@function_seminorm_scale R E (L B) (N B) (@finite_total_scalar_lp_norm_laws R E (mu B) (hm B) 1%:E) r _ hLp).
by rewrite (ger0_norm (ltW hr)) hN mulrA.
Qed.

Local Lemma lone_congr_on_ball (g w : E -> R) : L B w -> (forall x, B x -> g x=w x) -> L B g /\ N B g=N B w.
Proof.
move=> hw hOn.
have hEq : measure_almost_everywhere (mu B) [set x | g x=w x].
  exact: (@measure_almost_everywhere_mono R E (mu B) (hm B) B _ hOn
    (@measure_restrict_almost_everywhere_set R E Leb hLeb B)).
have hAE : measure_almost_equal (mu B) (total_scalar_function w) (total_scalar_function g).
  apply: (@measure_almost_everywhere_mono R E (mu B) (hm B) _ _ _ hEq)=> x hx.
  exists (w x); by split.
have hg : L B g.
  apply: (@total_scalar_lp_finite_equivalence R E (mu B) (hm B) 1 _).2.
  exact: (@measure_lp_function_almost_equal R E R^o (fun t : R^o => `|t|) (scalar_absolute_value_norm R)
    (mu B) (hm B) 1 _ _ ((@total_scalar_lp_finite_equivalence R E (mu B) (hm B) 1 _).1 hw) hAE).
split=> //.
rewrite /finite_total_scalar_lp_norm.
by rewrite (@total_scalar_lp_norm_almost_equal R E (mu B) (hm B) 1%:E g w hg hw hEq).
Qed.

Theorem mk2_6_11_ball_coordinate_zero_trace (u : X -> Y) (F : X -> H) :
  @mk2_6_16_vector_w1p_zero_trace R m k U hU 1 u F ->
  @mk2_6_16_vector_w1p_zero_trace R m k B hB 1 (fun x => u (f x)) (Sc F).
Proof.
move=> [[hu [hF [huL [hFL hw]]]] hApprox].
have hr0 : r != 0 := lt0r_neq0 hr.
have hV x : B x <-> U (f x) := @mk2_6_11_ball_coordinate_membership R m a r hr x.
have hu0 := @mk2_6_11_ball_coordinate_measurable R m a r hr YT u hu.
have hF0 := @mk2_6_11_ball_coordinate_measurable R m a r hr HT F hF.
have hFscale : M B HT (Sc F).
  apply: (@measurable_total_borel_postcomposition R E HT HT (mu B) (hm B) _ (fun t => r*:t) hF0).
  apply: continuous_borel_function.
  apply: (@metric_fixed_lipschitz_continuous R HT HT _ r (ltW hr))=> v w.
  by rewrite !inner_metric_distanceE -scalerBr inner_normZ (ger0_norm (ltW hr)).
have hLen : L B (fun x => NH (Sc F x)).
  have e : (fun x => NH (Sc F x)) = fun x => r*NH (F (f x)) by apply: funext=> x; rewrite inner_normZ (ger0_norm (ltW hr)).
  by rewrite e; exact: (scale_pull_lone hFL).1.
split.
- split=> //; split=> //; split; first exact: (pull_lone huL).1.
  split=> //.
  exact: (@mk2_6_11_ball_coordinate_weak_gradient R m k a r hr hB hU u F hw).
move=> eps he.
have hc : 0 < c by rewrite invr_gt0 exprn_gt0.
pose K := (1+r)*c.
have hK : 0 < K := mulr_gt0 (addr_gt0 ltr01 hr) hc.
have hd : 0 < eps/K by rewrite divr_gt0.
have [p [hp [hDp [hpU [hDpF hE]]]]] := hApprox _ hd.
pose phi y := tv U hU p y.
pose psi x := phi (f x).
have hPhi := @mk2_6_11_elliptic_system_test_of_distribution_test R m k U hU p.
have [hPsi hDPsi] := @mk2_6_11_affine_compact_test R m k U B a r hr0 hB hV phi hPhi.
have [q eQ] := @mk2_6_11_realize_elliptic_system_test R m k B hB psi hPsi.
have hGrad x : B x -> D B (tv B hB q) x = Sc (D U phi) x by move=> hx; rewrite eQ; exact: hDPsi.
have hErr x : B x -> NH (D B (tv B hB q) x-Sc F x)=r*NH (D U phi (f x)-F (f x)).
  by move=> hx; rewrite hGrad // -scalerBr inner_normZ (ger0_norm (ltW hr)).
have hGradN x : B x -> NH (D B (tv B hB q) x)=r*NH (D U phi (f x)).
  by move=> hx; rewrite hGrad // inner_normZ (ger0_norm (ltW hr)).
have hP0 : L B (fun x => NY (tv B hB q x)) by rewrite eQ; exact: (pull_lone hp).1.
have hG0 : L B (fun x => NH (D B (tv B hB q) x)) := (lone_congr_on_ball (scale_pull_lone hDp).1 hGradN).1.
have [hPV hNV] := pull_lone hpU.
have [hPG hNG] := scale_pull_lone hDpF.
have [hGE hGNE] := lone_congr_on_ball hPG hErr.
exists q; split=> //; split=> //; split.
- by rewrite eQ; exact: hPV.
split=> //.
rewrite hGNE hNG eQ hNV.
pose p0 := N U (fun x => NY (phi x-u x)).
pose p1 := N U (fun x => NH (D U phi x-F x)).
have hNu : 0 <= p0 := @function_seminorm_nonnegative R E (L U) (N U) (@finite_total_scalar_lp_norm_laws R E (mu U) (hm U) 1%:E) _ hpU.
have hNF : 0 <= p1 := @function_seminorm_nonnegative R E (L U) (N U) (@finite_total_scalar_lp_norm_laws R E (mu U) (hm U) 1%:E) _ hDpF.
have hC1 : c <= K by rewrite /K mulrDl mul1r lerDl mulr_ge0 ?ltW.
have hC2 : r*c <= K by rewrite /K mulrDl mul1r lerDr ltW.
apply: le_lt_trans (lerD (ler_wpM2r hNu hC1) (ler_wpM2r hNF hC2)) _.
rewrite -mulrDr mulrC -ltr_pdivlMr //; exact: hE.
Qed.
End DirichletAffineTrace.
