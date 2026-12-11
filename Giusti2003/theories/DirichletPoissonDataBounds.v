(** Giusti (2003), section 10.4, before (10.63). Obtain the
    quadratic and Campanato bounds for each column of the weak
    Hessian from the two estimates for its full quadratic moment. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts HilbertFormCompactness
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional Hom NormDifferentialUP
  CoveringFamilyUP MetricClosedBalls EllipticInwardBalls MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP
  ExtendedRealOrderLimit EllipticSystemForms CurrentMapDifferential ClassOneWeakHarmonic MeasureIntegralUniqueness.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryTangentialGradientMoment BoundaryScalarProjectionMoment.
From Federer Require Import EuclideanBallVolume EllipticFiniteTestIntegrals FiniteNormMetricPolish
  RestrictedFunctionMeasurability FiniteBorelProductRestriction MeasurableTotalBasic
  RadialHolderExtensionPolar MeasureAlmostUP MeasureAlmostBasic Bilinear BilinearNegation.
From Giusti2003 Require Import BoundaryHessianColumnAssembly BoundaryHessianCentredComparison
  BoundaryActualTraceErrors BoundaryBoundedVolumeMoments.
From Giusti2003 Require Import DirichletBallPoissonData DirichletBallCampanatoHessian.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPoissonDataBounds.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | `|x| < 1].
Local Notation nu := (measure_restrict Leb ball).
Local Notation hn := (measure_restrict_is_measure hLeb ball).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation M V f := (is_measure_measurable_function nu (partial_function_total (f : E -> V))).
Local Notation LY := (total_scalar_lp nu (2:R)%:E).
Local Notation D f := (@current_map_differential R m k ball f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation SY f := (fun x => (NY (f x))^+2).
Local Notation SH f := (fun x => (NH (f x))^+2).
Local Notation Hessian := ('I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation total W := (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Variable hB : forall x, ball x -> norm_domain_interior NX ball x.
Variables K H0 : R.

Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation col W := (fun i x => build (fun l j => W l i j x)).
Local Notation ob := (@metric_open_ball R E).
Local Notation cap x s := (ob (0:E) 1 `&` ob x s).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation Icap W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation D0 g := (@giusti_10_63_poisson_data R n k hB K H0 g).
Local Notation V0 := (@euclidean_unit_ball_volume R m).

Lemma giusti_10_63_poisson_columns_quadratic (g : X -> Y) (P : D0 g) :
  exists b : 'I_m -> R,
    (forall i, M HT (col (poisson_hessian P) i) /\ I (SH (col (poisson_hessian P) i)) (b i) /\
      0 <= b i <= K*poisson_load_moment P) /\
    \sum_(i < m) b i = poisson_hessian_moment P.
Proof.
pose W := poisson_hessian P.
have hI : I (total (fun i l => W l i)) (poisson_hessian_moment P).
  have e0 : total (fun i l => W l i)=total W by apply: funext=> x; rewrite exchange_big.
  by rewrite e0; exact: poisson_second_quadratic.
have [b [hB' hB0]] := @giusti_10_38_assembled_hessian_moments R E m k nu hn
  (fun i l => W l i) (poisson_hessian_moment P) (fun i l j => (poisson_second_derivative P l i j).1) hI.
exists b; split; last exact hB0.
have hPos i : 0 <= b i.
  have h := @total_integral_nonnegative R E nu _ _ hn (fun x => sqr_ge0 _) (hB' i).2.
  by rewrite lee_fin in h.
move=> i; have [hi hQ] := hB' i.
split=> //; split=> //.
apply/andP; split; first exact: hPos.
apply: le_trans _ (andP (poisson_hessian_bound P)).2.
rewrite -hB0 (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _.
Qed.

Theorem giusti_10_63_poisson_column_campanato : 0 <= K -> 0 <= H0 ->
  exists C, 0 <= C /\ forall (g : X -> Y) (P : D0 g) B,
    M YT g -> 0 <= B -> (forall x, NY (g x) <= B) ->
    forall z s, metric_closed_ball (0:E) 1 z -> 0 < s ->
    forall i, exists L q,
      Icap (cap z s) (fun x => (NH (col (poisson_hessian P) i x-L))^+2) q /\ q <= C*B^+2*s^+m.
Proof.
move=> hK hH0.
have [C0 [hC0 hCamp]] := @giusti_10_13_actual_ball_hessian_campanato R n k 1 ltr01 hB.
have hV0 := ltW (@euclidean_unit_ball_volumeE R m).2.
pose A := (2*H0+K+1)*V0+1.
have hA : 0 <= A by rewrite /A addr_ge0 ?mulr_ge0 ?ler01 // !addr_ge0 ?mulr_ge0 ?ler0n ?ler01.
exists (C0*A); split; first exact: mulr_ge0 hC0 hA.
move=> g P B hg hB0 hG z s hz hs i.
have eBall : ball = ob (0:E) 1.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have hVol : nu setT = V0%:E.
  by rewrite eBall /measure_restrict setIT elliptic_open_ball_measure // expr1n mulr1.
have hgAE : measure_almost_everywhere nu [set x : E | NY (g x) <= B].
  apply: (@measure_almost_everywhere_mono R E nu hn setT _ _ (measure_almost_everywhere_true hn)).
  by move=> x _; exact: hG.
have [a [ha /andP[_ haB]]] := @giusti_10_63_bounded_volume_square_moment R E Y dotY hY
  nu hn V0 B g hB0 hVol hg hgAE.
have hGB : poisson_load_moment P <= B^+2*V0.
  have h := EFin_inj (measure_integral_unique (poisson_load_quadratic P) ha).
  by rewrite h.
pose E0 := A*B^+2.
have hE0 : 0 <= E0 := mulr_ge0 hA (sqr_ge0 B).
have eE0 : E0 = (2*H0*(B^+2*V0)+B^+2)+K*(B^+2*V0)+B^+2*V0 by rewrite /E0 /A; ring.
have hX1 : 0 <= 2*H0*(B^+2*V0)+B^+2 := addr_ge0
  (mulr_ge0 (mulr_ge0 (ler0n R 2) hH0) (mulr_ge0 (sqr_ge0 B) hV0)) (sqr_ge0 B).
have hX2 : 0 <= K*(B^+2*V0) := mulr_ge0 hK (mulr_ge0 (sqr_ge0 B) hV0).
have hX3 : 0 <= B^+2*V0 := mulr_ge0 (sqr_ge0 B) hV0.
have hEw : poisson_hessian_moment P <= E0.
  apply: le_trans (andP (poisson_hessian_bound P)).2 (le_trans (@ler_wpM2l R _ hK _ _ hGB) _).
  have hL : K*(B^+2*V0) <= (2*H0*(B^+2*V0)+B^+2)+K*(B^+2*V0) by rewrite lerDr.
  apply: le_trans hL _.
  by rewrite eE0 lerDl.
have hEb : 2*(poisson_value_moment P+poisson_gradient_moment P+poisson_load_moment P)+B^+2 <= E0.
  have h := @ler_wpM2l R 2 (ler0n R 2) _ _ (le_trans (poisson_energy_bound P) (@ler_wpM2l R H0 hH0 _ _ hGB)).
  apply: le_trans (lerD h (lexx _)) _.
  have hL : 2*H0*(B^+2*V0)+B^+2 <= E0.
    by rewrite eE0 -addrA lerDl addr_ge0.
  by rewrite -mulrA in hL.
have hEg : B^+2*V0 <= E0 by rewrite eE0 lerDr addr_ge0.
have hSep := @finite_norm_metric_separable R Y NY (inner_norm_real_norm hY)
  k (@coordinate_basis R k) (@coordinate_basisP R k).
have hG0 := @measurable_total_constant R E YT nu hn 0.
have hgN : M YT (fun x => -g x).
  have h := @giusti_10_5_actual_field_difference_measurable R E Y dotY hY nu hn hSep (fun _ => 0) g hG0 hg.
  have e0 : (fun x => (0:Y)-g x) = (fun x => -g x) by apply: funext=> x; rewrite sub0r.
  by rewrite e0 in h.
have hgNI : I (SY (fun x => -g x)) (poisson_load_moment P).
  have e0 : SY (fun x => -g x) = SY g by apply: funext=> x; rewrite inner_normN.
  by rewrite e0; exact: poisson_load_quadratic.
have hWeak phi (hPhi : is_elliptic_system_test ball phi) : exists t,
    I (fun x => dotH (poisson_gradient P x) (D phi x)) t /\ I (fun x => dotY (-g x) (phi x)) t.
  have [t [ht hT]] := @poisson_equation R n k hB K H0 g P phi hPhi.
  exists t; split; first exact ht.
  have e0 : (fun x => dotY (-g x) (phi x)) = (fun x => -dotY (g x) (phi x)).
    by apply: funext=> x; rewrite (bilNl (inner_bilinear hY)).
  by rewrite e0.
have h0 : I (fun x => \sum_(l < m) \sum_(d < m) \sum_(j < k) ((poisson_hessian P) l d j x-0)^+2)
    (poisson_hessian_moment P).
  have e0 : (fun x => \sum_(l < m) \sum_(d < m) \sum_(j < k) ((poisson_hessian P) l d j x-0)^+2) =
      total (poisson_hessian P).
    apply: funext=> x; apply: eq_bigr=> l _; apply: eq_bigr=> d _; apply: eq_bigr=> j _.
    by rewrite subr0.
  by rewrite e0; exact: poisson_second_quadratic.
have [L [b [hb hQ]]] := @hCamp (poisson_value P) (fun x => -g x) (poisson_gradient P)
  (poisson_test P) (poisson_hessian P) (poisson_value_moment P) (poisson_gradient_moment P) (poisson_load_moment P)
  (poisson_value_error P) (poisson_gradient_error P) B (poisson_hessian_moment P) E0
  (poisson_value_quadratic P).1 (poisson_value_quadratic P).2
  (poisson_gradient_quadratic P).1 (poisson_gradient_quadratic P).2 hgN hgNI hB0
  (fun x => ltac:(by rewrite inner_normN; exact: hG)) hWeak (poisson_smooth_test P)
  (poisson_value_convergence P) (poisson_gradient_convergence P) (poisson_convergence P).1 (poisson_convergence P).2
  (poisson_first_derivative P) (poisson_second_derivative P) h0 hE0 hEw hEb hEg z s hz hs.
pose V := col (poisson_hessian P).
pose W j x := V j x-L j.
have [d [hd _]] := giusti_10_63_poisson_columns_quadratic P.
have hSub : cap z s `<=` ball by rewrite eBall; move=> x hx; exact: hx.1.
have hMV j : is_measure_measurable_function (mu (cap z s)) (partial_function_total (V j : E -> HT)).
  rewrite -(@measure_restrict_nested_subset R E Leb ball (cap z s) hSub).
  exact: (@measurable_function_for_restricted_measure R E HT nu hn (cap z s) _ (hd j).1).
have hMW j := @giusti_10_39_shifted_column_measurable R E m k (mu (cap z s)) (hm (cap z s)) (V j) (L j) (hMV j).
have [a0 [hA0 hA1]] := @giusti_10_39_hessian_column_moments R E m k (mu (cap z s)) (hm (cap z s)) W b hMW hb.
have hN j : 0 <= a0 j.
  have h := @total_integral_nonnegative R E (mu (cap z s)) _ _ (hm (cap z s)) (fun x => sqr_ge0 _) (hA0 j).
  by rewrite lee_fin in h.
exists (L i),(a0 i); split; first exact: hA0.
have hQB : b <= C0*A*B^+2*s^+m by move: hQ; rewrite /E0 mulrA.
apply: le_trans _ hQB.
rewrite -hA1 (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _.
Qed.
End DirichletPoissonDataBounds.
