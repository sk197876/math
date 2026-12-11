(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    The classical value and Hölder bounds pass to the continuous
    Sobolev representative on a concentric interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions EuclideanBallVolume NormClassOneUP AdmissibleDeformationRectifiableRestriction
  RealPower MeasureUP MeasureRestriction MeasureAlmostUP ConjugateExponents
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpClosure TotalScalarLpLattice
  FunctionLatticeSeminormUP FunctionSeminormDistance ScalarLipschitzExtensionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevClassicalGradient
  SobolevGradientLength MollificationLpRestriction
  PotentialMorreyBound PotentialMorreyCauchy PotentialMorreyRepresentative.
From GT2001 Require Import PotentialMorreyMollification PotentialMorreyHolder.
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
Variables (c : T) (p s r : R).
Local Notation B a := [set x : T | NX (x-c) < a].
Local Notation mu a := (measure_restrict Leb (B a)).
Local Notation hM a := (measure_restrict_is_measure hm (B a)).
Local Notation L a := (total_scalar_lp (mu a) p%:E).
Local Notation N a := (finite_total_scalar_lp_norm (mu a) p%:E).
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

Local Lemma weak_ball_uniform_approximants :
  (0 < n)%N -> n%:R < p -> 0 < s -> s < r -> L r f ->
  (forall j, L r (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists (v : nat -> X -> R) (D : nat -> X -> Hom X R^o) (b : X -> R),
    (forall i, is_norm_class_one_field NX NS O (v i) (D i)) /\
    (forall i, L s (v i)) /\
    norm_class_zero NX NS A b /\
    measure_almost_everywhere (mu s) [set x | b x=f x] /\
    (forall i, N s (fun z => NX (G (D i) z)) <= N s ell + N s (fun z => NX (G (D i) z-W z))) /\
    (forall e, 0 < e -> exists k, forall i, (k <= i)%N ->
      N s (fun x => v i x-f x) < e /\
      N s (fun x => NX (G (D i) x-W x)) < e) /\
    forall e, 0 < e -> exists k, forall i, (k <= i)%N ->
      forall x, A x -> `|v i x-b x| < e.
Proof.
move=> hn hp hs0 hs hf hw.
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
have hpE : (1%:E <= p%:E)%E by rewrite lee_fin ltW.
have [v [D [hD [hv [hG hApprox]]]]] :=
  @gt_7_26_interior_ball_classical_approximants R n c p s r f w hn hp1 hs hf hw.
have hR0 a : L r a -> L s a.
  by move=> ha; exact: (@gt_ball_lp_restriction R n c p s r a (ltW hp1) (ltW hs) ha).1.
have hfS := hR0 _ hf.
have hwS j : L s (fun x => W x j).
  have e : (fun x => W x j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: hR0 _ (hw j).1.
pose Law := @finite_total_scalar_lp_norm_laws R T (mu s) (hM s) p%:E.
pose Lattice := @total_scalar_lp_vector_lattice R T (mu s) (hM s) p%:E hpE.
have hDist := @function_seminorm_distance_laws R T (L s) (N s) Lattice Law.
have hSub a b : L s a -> L s b -> L s (fun x => a x-b x) :=
  @total_scalar_lp_subtract R T (mu s) (hM s) p%:E a b.
have hLen (P Q : X -> X) :
    (forall j, L s (fun x => P x j)) -> (forall j, L s (fun x => Q x j)) ->
    L s (fun x => NX (P x-Q x)).
  move=> hP hQ.
  apply: (@gt_sobolev_gradient_length_lp R T n (mu s) (hM s) p (ltW hp1)).
  move=> j; have e : (fun x : T => (P x-Q x) j) = (fun x : T => P x j-Q x j).
    by apply: funext=> x; rewrite !ffunE.
  by rewrite e; exact: hSub (hP j) (hQ j).
pose g i j x := NX (G (D i) x-G (D j) x).
pose z i x := NX (G (D i) x-W x).
have hg i j : L s (g i j) := hLen _ _ (hG i) (hG j).
have hz i : L s (z i) := hLen _ _ (hG i) hwS.
have hCauchy e : 0 < e -> exists j, forall i k, (j <= i)%N -> (j <= k)%N ->
    N s (fun x => v i x-v k x) < e /\ N s (g i k) < e.
  move=> he.
  have he2 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
  have [j hj] := hApprox _ he2.
  exists j=> i k hi hk.
  have [hiF hiG] := hj i hi.
  have [hkF hkG] := hj k hk.
  have hVF := hDist.2.2.2 (v i) f (v k) (hv i) hfS (hv k).
  rewrite (hDist.2.2.1 f (v k) hfS (hv k)) /function_seminorm_distance in hVF.
  split; first by apply: le_lt_trans hVF _; lra.
  have hZ := @total_scalar_lp_add R T (mu s) (hM s) p%:E _ _ (hz i) (hz k).
  have hDom x : `|g i k x| <= `|z i x+z k x|.
    rewrite /g /z ger0_norm ?inner_norm_nonnegative //.
    rewrite ger0_norm; last by rewrite addr_ge0 ?inner_norm_nonnegative.
    have ex : G (D i) x-G (D k) x = (G (D i) x-W x) + - (G (D k) x-W x).
      by rewrite opprB addrA subrK.
    by rewrite {1}ex; apply: (le_trans (inner_norm_triangle hX _ _)); rewrite inner_normN.
  have hN := @finite_total_scalar_lp_norm_order R T (mu s) (hM s) p%:E _ _ (hg i k) hZ hDom.
  apply: le_lt_trans (le_trans hN (function_seminorm_triangle Law (hz i) (hz k))) _.
  by lra.
have hK : [set x : T | NX (x-c) <= s] `<=` O.
  move=> x hx; change (is_true (NX (x-c) <= s)) in hx.
  change (is_true (NX (x-c) < (s+r)/2)); lra.
have [b [hb hUniform]] := @gt_7_26_ball_classical_approximants_uniform_limit R n p s c
  O hO v D hn hp hs0 hK hD hv hg hCauchy.
have hRep : measure_almost_everywhere (mu s) [set x | b x=f x].
  apply: (@gt_7_26_uniform_limit_almost_represents R T (mu s) (hM s) p A v f b
      (ltW hp1) (@measure_restrict_almost_everywhere_set R T Leb hm A) hv hfS _ hUniform).
  move=> e he; have [k hk] := hApprox e he.
  by exists k=> i hi; exact: (hk i hi).1.
have hell : L s ell := @gt_sobolev_gradient_length_lp R T n (mu s) (hM s) p (ltW hp1) _ hwS.
have hGradBound i : N s (fun y => NX (G (D i) y)) <= N s ell + N s (z i).
  pose elli y := NX (G (D i) y).
  have hEllI := @gt_sobolev_gradient_length_lp R T n (mu s) (hM s) p (ltW hp1) _ (hG i).
  have hEllSum := @total_scalar_lp_add R T (mu s) (hM s) p%:E _ _ hell (hz i).
  apply: le_trans _ (function_seminorm_triangle Law hell (hz i)).
  apply: (@finite_total_scalar_lp_norm_order R T (mu s) (hM s) p%:E _ _ hEllI hEllSum)=> y.
  change (is_true (`|elli y| <= `|ell y + z i y|)).
  rewrite !ger0_norm ?addr_ge0 ?inner_norm_nonnegative //.
  have eY : G (D i) y = W y + (G (D i) y-W y) by rewrite [W y+_]addrC subrK.
  by rewrite {1}/elli {1}eY; exact: inner_norm_triangle.
exists v,D,b; split=> //; split=> //; split=> //; split=> //; by split.
Qed.

Theorem gt_7_26_weak_ball_local_value_bound :
  (0 < n)%N -> n%:R < p -> 0 < s -> s < r -> L r f ->
  (forall j, L r (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists h : X -> R, norm_class_zero NX NS A h /\
    measure_almost_everywhere (mu s) [set x | h x=f x] /\
    forall x, A x -> `|h x| <= (real_power m q^-1/m)*N s f
      + (2*C*factor)*real_power s gamma*N s ell.
Proof.
move=> hn hp hs0 hs hf hw.
have [v [D [b [hD [hv [hb [hRep [hGrad hApprox0]]]]]]]] :=
  weak_ball_uniform_approximants hn hp hs0 hs hf hw.
have [hApprox hUniform] := hApprox0.
exists b; do 2 (split=> //).
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
have hfS := (@gt_ball_lp_restriction R n c p s r f (ltW hp1) (ltW hs) hf).1.
pose Law := @finite_total_scalar_lp_norm_laws R T (mu s) (hM s) p%:E.
have hK : [set x : T | NX (x-c) <= s] `<=` O.
  move=> x hx; change (is_true (NX (x-c) <= s)) in hx.
  change (is_true (NX (x-c) < (s+r)/2)); lra.
pose z i x := NX (G (D i) x-W x).
move=> x hx.
pose a := real_power m q^-1/m.
pose d := (2*C*factor)*real_power s gamma.
have ha : 0 <= a.
  rewrite /a divr_ge0 ?real_power_nonnegative //.
  rewrite mulr_ge0 ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R n).2.
have hC : 0 <= C.
  rewrite divr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n //.
  exact: ltW (euclidean_unit_ball_volumeE R n).2.
have hTwo : (0 : R) <= 2 by rewrite ler0n.
have hd : 0 <= d := mulr_ge0 (mulr_ge0 (mulr_ge0 hTwo hC)
  (real_power_nonnegative _ _)) (real_power_nonnegative _ _).
apply/ler_addgt0Pr=> e he.
pose delta := e/(1+a+d).
have hden : 0 < 1+a+d by lra.
have hdelta : 0 < delta by rewrite /delta divr_gt0.
have [j hj] := hApprox _ hdelta.
have [k hk] := hUniform _ hdelta.
pose i := (j+k)%N.
have [hf0 hg0] := hj i (leq_addr k j).
have hi := hk i (leq_addl j k) x hx.
have hP := @gt_7_26_local_class_one_ball_value_bound R n p s c O hO (v i) (D i)
  hn hp hs0 hK (hD i) (hv i) x hx.
pose elli y := NX (G (D i) y).
have hGradBound := hGrad i.
have hFBound : N s (v i) <= N s f + N s (fun y => v i y-f y).
  have hN := function_seminorm_triangle Law hfS (@total_scalar_lp_subtract R T (mu s) (hM s) p%:E _ _ (hv i) hfS).
  have eF : (fun y : T => f y+(v i y-f y)) = v i by apply: funext=> y; rewrite [f y+_]addrC subrK.
  by rewrite eF in hN.
have hA : (real_power m q^-1 * N s (v i))/m = a*N s (v i) by rewrite /a mulrAC.
rewrite hA -/d -/elli in hP.
have hBound := le_trans hP (lerD (ler_wpM2l ha hFBound) (ler_wpM2l hd hGradBound)).
have hIneq := lerD (ler_wpM2l ha (ltW hf0)) (ler_wpM2l hd (ltW hg0)).
have hTotal : (1+a+d)*delta = e.
  by rewrite /delta mulrCA mulfV ?mulr1 // gt_eqF.
have hR : `|b x| <= `|v i x|+`|v i x-b x|.
  have h := ler_normD (v i x) (- (v i x-b x)).
  have ePoint : v i x + -(v i x-b x) = b x by lra.
  by rewrite ePoint normrN in h.
change (is_true (`|b x| <= a*N s f + d*N s ell + e)).
rewrite -hTotal !mulrDl mul1r.
nra.
Qed.
End WeakLocal.

Section WeakHolder.
Variables (R : realType) (n : nat) (p : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation mu a r := (measure_restrict Leb (B a r)).
Local Notation L a r := (total_scalar_lp (mu a r) p%:E).
Local Notation N a r := (finite_total_scalar_lp_norm (mu a r) p%:E).
Local Notation gamma := (1-n%:R/p).

Theorem gt_7_19_weak_ball_local_holder :
  (0 < n)%N -> n%:R < p ->
  exists M : R, 0 <= M /\
    forall (a : T) (s r : R) (f : X -> R) (w : 'I_n -> X -> R),
    0 < s -> s < r -> L a r f ->
    (forall j, L a r (w j) /\
      @has_weak_derivative R n (B a r) (@gt_ball_norm_domain_interior R n a r) 1%N
        (gt_one_coordinate_multiindex j) f (w j)) ->
    exists b : X -> R, norm_class_zero NX NS (B a s) b /\
      measure_almost_everywhere (mu a s) [set x | b x=f x] /\
      forall x y, B a (s/2) x -> B a (s/2) y ->
        `|b x-b y| <= M*real_power (NX (x-y)) gamma*
          N a s (fun z => NX ([ffun j => w j z] : X)).
Proof.
move=> hn hp.
have [M [hM hHolder]] := @gt_7_17_ball_class_one_holder R n p hn hp.
exists M; split; first exact hM.
move=> a s r f w hs0 hs hf hw.
have [v [D [b [hD [hv [hb [hRep [hGrad [hApprox hUniform]]]]]]]]] :=
  @weak_ball_uniform_approximants R n a p s r f w hn hp hs0 hs hf hw.
exists b; split; first exact hb.
split; first exact hRep.
move=> x y hx hy.
have hxA : B a s x by apply: lt_le_trans hx _; lra.
have hyA : B a s y by apply: lt_le_trans hy _; lra.
have hK : [set z : T | NX (z-a) <= s] `<=` B a ((s+r)/2).
  move=> z hz; change (is_true (NX (z-a) <= s)) in hz.
  change (is_true (NX (z-a) < (s+r)/2)); lra.
pose C := M*real_power (NX (x-y)) gamma.
have hC : 0 <= C := mulr_ge0 hM (real_power_nonnegative _ _).
apply/ler_addgt0Pr=> e he.
pose d := e/(2+C).
have hDen : 0 < 2+C by lra.
have hd : 0 < d by rewrite /d divr_gt0.
have [j hj] := hApprox d hd.
have [k hk] := hUniform d hd.
pose i := (j+k)%N.
have hF := (hj i (leq_addr k j)).2.
have hxI := hk i (leq_addl j k) x hxA.
have hyI := hk i (leq_addl j k) y hyA.
have hP := @hHolder a s (B a ((s+r)/2)) (v i) (D i) hs0 hK
  (@gt_ball_norm_domain_interior R n a ((s+r)/2)) (hD i) x y hx hy.
have hBound := le_trans hP (ler_wpM2l hC (hGrad i)).
have eXY : b x-b y = -(v i x-b x)+(v i x-v i y)+(v i y-b y) by lra.
have hTriangle : `|b x-b y| <= `|v i x-b x|+`|v i x-v i y|+`|v i y-b y|.
  rewrite eXY; apply: le_trans (ler_normD _ _) _.
  rewrite lerD2r; apply: le_trans (ler_normD _ _) _.
  by rewrite normrN.
have eD : (2+C)*d=e by rewrite /d mulrC divfK ?gt_eqF.
change (is_true (`|b x-b y| <= C*N a s (fun z => NX ([ffun j => w j z] : X)) + e)).
rewrite -eD.
nra.
Qed.
End WeakHolder.
