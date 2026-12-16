(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Add the zero-trace Dirichlet correction to a classical
    approximant and control both quadratic approximation errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanRankOneInner EuclideanHomInnerCharts FiniteCoordinates HomCompositionDeterminant Hom
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric RealNormUP NormMetric HilbertFormCompactness
  FiniteNormMetricPolish VectorDaniellHypotheses RealMetricBackground BorelFunctionUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableTotalBasic
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialMorreyMollification.
From Giusti2003 Require Import DirichletEuclideanMeasurability BoundaryTraceDifferenceMoment
  BoundaryMeasurableScalarProduct.
From Menne2013 Require Import NearIdentityLoadNorm InteriorApproximationCorrection.
From Menne2013 Require Import InteriorVectorApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorCorrectedApproximant.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hU a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation M W E f := (is_measure_measurable_function (mu W) (partial_function_total (f : T -> E))).
Local Notation I W F b := (is_measure_integral (mu W) (real_total_integrand F) b%:E).
Local Notation SqY f := (fun x : T => (NY (f x))^+2).
Local Notation SqH f := (fun x : T => (NH (f x))^+2).
Local Notation Len f := (fun x : T => NH (f x)).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation L2 W := (total_scalar_lp (mu W) (2:R)%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation WE W coeff F phi := (fun x => elliptic_form_value (coeff x) (F x) (d W phi x)).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmP : m%:R < p).

Local Lemma quad_moment_square (W : set T) (F : X -> R) b :
  I W (fun x => (F x)^+2) b -> 0 <= b.
Proof.
move=> hb.
have h := @total_integral_nonnegative R T (mu W) _ _ (hm W) (fun x => sqr_ge0 (F x)) hb.
by move: h; rewrite lee_fin.
Qed.

Theorem menne_3_4_corrected_approximant_in_lp :
  exists (A0 : A) (eps : R), (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\
  forall (a : T) s r tol (coeff : X -> A) (u : X -> Y) (F : X -> H),
    0 < s -> s < r -> 0 < tol ->
    (forall x, B a s x -> (op (A0-coeff x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    (forall j, L2 (B a r) (fun x => u x j)) ->
    (forall i j, L2 (B a r) (fun x => F x (ex i) j) /\
      has_weak_derivative (hU a r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) ->
    (forall phi, is_elliptic_system_test (B a s) phi -> I (B a s) (WE (B a s) coeff F phi) 0) ->
    exists (v : X -> Y) (G : X -> H) b c t,
      (forall j, L2 (B a s) (fun x => v x j)) /\
      (forall i j, has_weak_derivative (hU a s) (gt_one_coordinate_multiindex i)
        (fun x => v x j) (fun x => G x (ex i) j)) /\
      M (B a s) HT G /\ L (B a s) p (Len G) /\ I (B a s) (SqH G) b /\
      M (B a s) HT (fun x => G x-F x) /\ I (B a s) (SqH (fun x => G x-F x)) c /\ c <= 34*k%:R*tol^+2 /\
      M (B a s) YT (fun x => v x-u x) /\ I (B a s) (SqY (fun x => v x-u x)) t /\
      t <= 2*(1+16*s^+2)*k%:R*tol^+2 /\
      forall phi, is_elliptic_system_test (B a s) phi -> I (B a s) (WE (B a s) coeff G phi) 0.
Proof.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have [A0 [eps [hRef [he hSolve]]]] := @menne_3_4_correct_approximation_on_ball R n k p hp hmP.
exists A0,eps; split; first exact hRef.
split; first exact he.
move=> a s r tol coeff u F hs hsr htol hClose hBorel hu hWeak hEquation.
pose W := B a s.
have [v [P [b [c [t [hv [hDV [hP [hPL [hb [hE [hc [hcCap [hErrV [ht htCap]]]]]]]]]]]]]]] :=
  @menne_3_4_vector_interior_approximation R m k a s r tol p u F
    (ltn0Sn n) hs hsr htol hp1 hu hWeak.
have [w [Q [q [t0 [hw [hDq [hQ [hQL [hq [ht0 [hTq [hQcap hSol]]]]]]]]]]]] :=
  hSolve a s coeff F P b c hs hClose hBorel hP hb hPL hE hc hEquation.
pose V x := v x+w x.
pose G x := P x+Q x.
have hb0 := quad_moment_square hb.
have hq0 := quad_moment_square hq.
have hc0 := quad_moment_square hc.
have ht00 := quad_moment_square ht0.
have hqCap : q <= 16*c.
  have e : (4*Num.sqrt c)^+2 = 16*c by rewrite exprMn (sqr_sqrtr hc0); ring.
  rewrite -e -(sqr_sqrtr hq0) (ler_sqr (sqrtr_ge0 _) (mulr_ge0 (ler0n R 4) (sqrtr_ge0 _))).
  exact hQcap.
have hSepY := @finite_norm_metric_separable R Y NY (inner_norm_real_norm hY) _ ey (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH GH _ _
  (@hom_rank_one_baseP R X Y m k ex (@coordinate_basisP R m) ey (@coordinate_basisP R k)).
have hWM := @giusti_10_61_euclidean_value_measurable R T k (mu W) (hm W) w (fun j => (hw j).2.1).
have hNeg (E : lmodType R) (ip : E -> E -> R) (hI : is_inner_product ip)
    (hSep : is_separable_normed_space (inner_norm_real_norm hI)) (D : X -> E) d0 :
  M W (inner_metric_space hI) D -> I W (fun x => (inner_norm hI (D x))^+2) d0 ->
  M W (inner_metric_space hI) (fun x => -D x) /\ I W (fun x => (inner_norm hI (-D x))^+2) d0.
  move=> hD hd.
  have hC := @measurable_total_constant R T (real_norm_metric_space (@scalar_absolute_value_norm R)) (mu W) (hm W) (-1).
  have hSub := @giusti_10_1_measurable_scalar_product R T E ip hI (mu W) (hm W) hSep (fun _ => -1) D hC hD.
  have e : (fun x => (-1:R)*:D x)=(fun x => -D x) by apply: funext=> x; rewrite scaleN1r.
  rewrite e in hSub; split; first exact hSub.
  by apply: (measure_integral_graph_equivalent _ hd)=> x z; rewrite !real_total_integrand_graph inner_normN.
have [g [[hGM hGI] _]] := @giusti_10_25_field_difference_moment R T H dot hH (mu W) (hm W) hSepH
  P (fun x => -Q x) b q (conj hP hb) (@hNeg H dot hH hSepH Q q hQ hq).
have eG : (fun x => P x- -Q x)=G by apply: funext=> x; rewrite /G opprK.
rewrite eG in hGM.
have eGS := congr1 (fun D : X -> H => SqH D) eG.
rewrite eGS in hGI.
have hLP := @total_scalar_lp_add R T (mu W) (hm W) p%:E _ _ hPL hQL.
have hDom : measure_almost_everywhere (mu W) [set x : T | NH (G x) <= NH (P x)+NH (Q x)].
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _ (measure_almost_everywhere_true (hm W))).
  by move=> x _; exact: inner_norm_triangle hH _ _.
have hGp := (@menne_3_2_positive_lp_almost_domination R T (mu W) (hm W) p _ _ hLP
  (@menne_3_4_gradient_length_measurable R m k a s G hGM)
  (fun _ => inner_norm_nonnegative hH _) (fun _ => addr_ge0 (inner_norm_nonnegative hH _) (inner_norm_nonnegative hH _)) hDom).1.
have [ce [[hCM hCI] hCapG]] := @giusti_10_25_field_difference_moment R T H dot hH (mu W) (hm W) hSepH
  Q (fun x => F x-P x) q c (conj hQ hq) (conj hE hc).
have eGC : (fun x => Q x-(F x-P x)) = (fun x => G x-F x).
  by apply: funext=> x; rewrite /G opprB addrCA addrA.
have eGCS := congr1 (fun D : X -> H => SqH D) eGC.
rewrite eGC in hCM; rewrite eGCS in hCI.
have hCB : ce <= 34*k%:R*tol^+2.
  have h := le_trans (ler_norm ce) (le_trans hCapG (ler_wpM2l (ler0n R 2) (lerD hqCap (lexx c)))).
  have e : 2*(16*c+c)=34*c by ring.
  rewrite e in h.
  have hh := le_trans h (ler_wpM2l (ler0n R 34) hcCap).
  by move: hh; rewrite mulrA.
have [te [[hTM hTI] hCapY]] := @giusti_10_25_field_difference_moment R T Y (@euclidean_inner_product R k)
  hY (mu W) (hm W) hSepY (fun x => v x-u x) (fun x => -w x) t t0
  (conj hErrV ht) (@hNeg Y (@euclidean_inner_product R k) hY hSepY w t0 hWM ht0).
have eVC : (fun x => (v x-u x)- -w x)=(fun x => V x-u x).
  by apply: funext=> x; rewrite /V opprK addrAC.
have eVCS := congr1 (fun D : X -> Y => SqY D) eVC.
rewrite eVC in hTM; rewrite eVCS in hTI.
have hTB : te <= 2*(1+16*s^+2)*k%:R*tol^+2.
  have hT := le_trans hTq (ler_wpM2l (sqr_ge0 _) hqCap).
  have hF := mulr_ge0 (sqr_ge0 s) (ler0n R 16).
  have hTT := ler_wpM2l hF hcCap.
  have e : s^+2*(16*c)=(s^+2*16)*c by ring.
  rewrite e in hT.
  have h := le_trans (ler_norm te) (le_trans hCapY (ler_wpM2l (ler0n R 2)
    (lerD htCap (le_trans hT hTT)))).
  have e2 : 2*(k%:R*tol^+2+s^+2*16*(k%:R*tol^+2)) = 2*(1+16*s^+2)*k%:R*tol^+2 by ring.
  by rewrite e2 in h.
exists V,G,g,ce,te; split.
- move=> j; have e : (fun x => V x j)=(fun x => v x j+w x j)
    by apply: funext=> x; rewrite /V ffunE.
  by rewrite e; exact: (@total_scalar_lp_add R T (mu W) (hm W) (2:R)%:E _ _ (hv j) (hw j)).
split.
- move=> i j.
  have eV : (fun x => V x j)=(fun x => v x j+w x j)
    by apply: funext=> x; rewrite /V ffunE.
  have eD : (fun x => G x (ex i) j)=(fun x => P x (ex i) j+Q x (ex i) j)
    by apply: funext=> x; rewrite /G hom_addE ffunE.
  by rewrite eV eD; exact: weak_derivative_add (hDV i j) (hDq i j).
split; first exact hGM.
split; first exact hGp.
split; first exact hGI.
split; first exact hCM.
split; first exact hCI.
split; first exact hCB.
split; first exact hTM.
split; first exact hTI.
by split.
Qed.
End InteriorCorrectedApproximant.
