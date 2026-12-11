(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    The mean of a weakly differentiable function and its gradient
    may be controlled at different finite exponents. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions EuclideanBallVolume NormClassOneUP AdmissibleDeformationRectifiableRestriction
  RealPower MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic ConjugateExponents
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpClosure TotalScalarLpLattice
  FunctionLatticeSeminormUP FunctionSeminormDistance ScalarLipschitzExtensionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevClassicalGradient
  SobolevGradientLength MollificationLpRestriction
  PotentialMorreyCauchy PotentialMorreyRepresentative.
From GT2001 Require Import PotentialMorreyMollification PotentialMorreyBound PotentialMorreyLpBoundPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakLocal.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (c : T) (p s r t : R).
Local Notation B a := [set x : T | NX (x-c) < a].
Local Notation mu a := (measure_restrict Leb (B a)).
Local Notation hM a := (measure_restrict_is_measure hm (B a)).
Local Notation L a t := (total_scalar_lp (mu a) t%:E).
Local Notation N a t := (finite_total_scalar_lp_norm (mu a) t%:E).
Local Notation U := (B r).
Local Notation hU := (@gt_ball_norm_domain_interior R n c r).
Local Notation A := (B s).
Local Notation O := (B ((s+r)/2)).
Local Notation hO := (@gt_ball_norm_domain_interior R n c ((s+r)/2)).
Local Notation m := (omega*s^+n).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Variables (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation G D x := (@gt_classical_gradient R n D x).
Local Notation ell := (fun x : X => NX (W x)).

Local Notation q0 := (finite_conjugate_exponent t).
Local Notation CA := (real_power m q0^-1/m).
Local Notation CD := ((2*C*factor)*real_power s gamma).

Theorem gt_7_26_weak_ball_local_mixed_value_bound :
  (0 < n)%N -> n%:R < p -> 1 < t -> 0 < s -> s < r -> L r t f ->
  (forall j, L r p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  measure_almost_everywhere (mu s) [set x : T | `|f x| <= CA*N s t f+CD*N s p ell].
Proof.
move=> hn hp ht hs0 hs hf hw.
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
have [v [D [hD [hv [hG hApprox]]]]] :=
  @gt_7_26_interior_ball_classical_approximants_mixed R n c p s r f w t hn ht hp1 hs hf hw.
have hfS := (@gt_ball_lp_restriction R n c t s r f (ltW ht) (ltW hs) hf).1.
have hwS j : L s p (fun x => W x j).
  have ew : (fun x => W x j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite ew; exact: (@gt_ball_lp_restriction R n c p s r _ (ltW hp1) (ltW hs) (hw j).1).1.
pose Law := @finite_total_scalar_lp_norm_laws R T (mu s) (hM s) p%:E.
pose VLaw := @finite_total_scalar_lp_norm_laws R T (mu s) (hM s) t%:E.
pose z i x := NX (G (D i) x-W x).
have hz i : L s p (z i).
  apply: (@gt_sobolev_gradient_length_lp R T n (mu s) (hM s) p (ltW hp1)).
  move=> j.
  have e0 : (fun x => (G (D i) x-W x) j) = fun x => G (D i) x j-W x j.
    by apply: funext=> x; rewrite !ffunE.
  rewrite e0.
  exact: (@total_scalar_lp_subtract R T (mu s) (hM s) p%:E _ _ (hG i j) (hwS j)).
have hK : [set x : T | NX (x-c) <= s] `<=` O.
  move=> x hx; change (is_true (NX (x-c) <= s)) in hx.
  change (is_true (NX (x-c) < (s+r)/2)); lra.
pose a := CA.
pose d := CD.
have ha : 0 <= a by rewrite /a divr_ge0 ?real_power_nonnegative //
  mulr_ge0 ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R n).2.
have hC : 0 <= C by rewrite divr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n //;
  exact: ltW (euclidean_unit_ball_volumeE R n).2.
have hd : 0 <= d := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) hC)
  (real_power_nonnegative _ _)) (real_power_nonnegative _ _).
have hell : L s p ell := @gt_sobolev_gradient_length_lp R T n (mu s) (hM s) p (ltW hp1) _ hwS.
apply: (@gt_7_26_lp_approximation_preserves_bound R T (mu s) (hM s) t v f _ (ltW ht) hv hfS).
- move=> e he; have [j hj] := hApprox _ he.
  by exists j=> i hi; exact: (hj i hi).1.
move=> e he.
pose delta := e/(1+a+d).
have hden : 0 < 1+a+d by lra.
have hdelta : 0 < delta by rewrite /delta divr_gt0.
have [j hj] := hApprox _ hdelta.
exists j=> i hi.
have [hf0 hg0] := hj i hi.
apply: (@measure_almost_everywhere_mono R T (mu s) (hM s) A _ _
  (@measure_restrict_almost_everywhere_set R T Leb hm A))=> x hx.
have hP := @gt_7_26_local_class_one_ball_value_bound_mixed R n p s c O hO (v i) (D i) t
  hn ht hp hs0 hK (hD i) (hv i) x hx.
pose elli y := NX (G (D i) y).
have hEllI := @gt_sobolev_gradient_length_lp R T n (mu s) (hM s) p (ltW hp1) _ (hG i).
have hEllSum := @total_scalar_lp_add R T (mu s) (hM s) p%:E _ _ hell (hz i).
have hGradBound : N s p elli <= N s p ell + N s p (z i).
  apply: le_trans _ (function_seminorm_triangle Law hell (hz i)).
  apply: (@finite_total_scalar_lp_norm_order R T (mu s) (hM s) p%:E _ _ hEllI hEllSum)=> y.
  change (is_true (`|elli y| <= `|ell y + z i y|)).
  rewrite !ger0_norm ?addr_ge0 ?inner_norm_nonnegative //.
  have eY : G (D i) y = W y + (G (D i) y-W y) by rewrite [W y+_]addrC subrK.
  by rewrite {1}/elli {1}eY; exact: inner_norm_triangle.
have hFBound : N s t (v i) <= N s t f + N s t (fun y => v i y-f y).
  have hN := function_seminorm_triangle VLaw hfS (@total_scalar_lp_subtract R T (mu s) (hM s) t%:E _ _ (hv i) hfS).
  have eF : (fun y : T => f y+(v i y-f y)) = v i by apply: funext=> y; rewrite [f y+_]addrC subrK.
  by rewrite eF in hN.
have hA : (real_power m q0^-1 * N s t (v i))/m = a*N s t (v i) by rewrite /a mulrAC.
rewrite hA -/d -/elli in hP.
have hBound := le_trans hP (lerD (ler_wpM2l ha hFBound) (ler_wpM2l hd hGradBound)).
have hIneq := lerD (ler_wpM2l ha (ltW hf0)) (ler_wpM2l hd (ltW hg0)).
have hTotal : (1+a+d)*delta = e.
  by rewrite /delta mulrCA mulfV ?mulr1 // gt_eqF.
change (is_true (`|v i x| <= a*N s t f+d*N s p ell+e)).
rewrite -hTotal !mulrDl mul1r.
nra.
Qed.
End WeakLocal.
