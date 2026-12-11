(** Federer (1969), 4.2.26, p. 427: "Since ||R_i||(U) -> M^nu(T) < oo
    it suffices to show that for every Lipschitzian real valued function
    u on U the sequence of numbers ||R_i||(u) converges."  The reduction
    rests on the uniform density of Lipschitzian functions in K(U),
    which Federer leaves implicit.  This file proves it by the
    inf-convolution v(x) = inf {F(y) + L dist(x,y): y} of a function F in
    K(X) on a metric space X ([nu_compact_lipschitz_approximation]), and
    transfers it to K(U) for open U in R^n through the extension by zero
    ([federer_4_2_26_lipschitz_density]). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormBoundedLinearTopology LipschitzUP CurrentDomain
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm
  CompactFunctionUniformContinuity OpenSubspaceExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_compact_lipschitz_approximation]: Federer 4.2.26,
    p. 427, "it suffices to show that for every Lipschitzian real valued
    function u on U the sequence of numbers ||R_i||(u) converges".
    Proof detail supplied (the uniform density of Lipschitzian functions,
    implicit in the printed text): every F in K(X), X a metric space, is
    uniformly approximated by the Lipschitzian inf-convolution
    v(x) = inf {F(y) + L dist(x,y): y in X}, L = (2 sup|F| + 1)/d, d a
    modulus of uniform continuity of F for e. *)
Theorem nu_compact_lipschitz_approximation (R:realType) (X:metricType R)
    (F:X->R):
  compactly_supported_continuous_functions F->forall e:R,0<e->
  exists v:X->R,@is_metric_lipschitz R X (real_line_metric R) setT v/\
    forall x,`|F x-v x|<=e.
Proof.
move=>hF e he.
have hN:=compact_support_uniform_norm_specification hF.
set M0:=compact_support_uniform_norm F in hN.
have hM0:0<=M0:=uniform_function_norm_nonnegative hN.
have hFb y:-M0<=F y<=M0.
  by rewrite -ler_norml; exact:uniform_function_norm_bound.
have [d [hd hud]]:=compact_function_uniform_continuity hF he.
pose L:=(2*M0+1)/d.
have hL:0<L by rewrite divr_gt0 //; lra.
have hLd:L*d = 2*M0+1 by rewrite /L divfK // gt_eqF.
pose E x:=[set F y+L*mdist x y|y in [set: X]].
have hE0 x:E x!=set0 by exists (F x+L*mdist x x); exists x.
have hEhas x:has_lbound (E x).
  exists (-M0)=>z [y _ <-].
  have:=hFb y; have:=mulr_ge0 (ltW hL) (mdist_ge0 x y); lra.
pose v x:=inf (E x).
have hvle x y:v x<=F y+L*mdist x y.
  by apply:(ge_inf (hEhas x)); exists y.
have hvge x c:(forall y,c<=F y+L*mdist x y)->c<=v x.
  by move=>hc; apply:(lb_le_inf (hE0 x))=>z [y _ <-].
have hlip x x':v x<=v x'+L*mdist x x'.
  rewrite -lerBlDr; apply:hvge=>y.
  have h1:=hvle x y.
  have h2:L*mdist x y<=L*(mdist x x'+mdist x' y).
    by rewrite ler_wpM2l ?(ltW hL) // metric_triangle.
  rewrite mulrDr in h2; lra.
exists v; split.
  exists L; split=>//; split; first exact:ltW.
  move=>x y _ _; rewrite real_line_metric_distanceE ler_norml.
  have:=hlip x y; have:=hlip y x; rewrite metric_sym; lra.
move=>x; rewrite ler_norml.
have h1:=hvle x x; rewrite mdistxx mulr0 addr0 in h1.
suff h2:F x-e<=v x by apply/andP; split; lra.
apply:hvge=>y; have hy0:=mulr_ge0 (ltW hL) (mdist_ge0 x y).
have [hxy|hxy]:=ltP (mdist x y) d.
  have:=hud x y hxy; rewrite ltr_norml; lra.
have:L*d<=L*mdist x y by rewrite ler_wpM2l ?(ltW hL).
have:=hFb x; have:=hFb y; lra.
Qed.

Section NuLipschitzDensity.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).

(** Source for [federer_4_2_26_lipschitz_density]: Federer 4.2.26,
    p. 427, "it suffices to show that for every Lipschitzian real valued
    function u on U the sequence of numbers ||R_i||(u) converges".
    Proof detail supplied: for f in K(U) and e > 0 there is a
    Lipschitzian function v on R^n with |f(y) - v(y)| <= e for all y in
    U (apply [nu_compact_lipschitz_approximation] to the extension of f
    by 0, which lies in K(R^n) because U is open). *)
Theorem federer_4_2_26_lipschitz_density (f:UT->R):
  compactly_supported_continuous_functions f->forall e:R,0<e->
  exists v:X->R,@is_metric_lipschitz R XT (real_line_metric R) setT v/\
    forall y:UT,`|f y-v (set_val y)|<=e.
Proof.
move=>hf e he.
have hUo:@open XT U.
  rewrite openE=>z hz.
  exact:((@norm_domain_interior_neighbourhood R X NX hNX U z).1 (hU hz)).
have hF:=@open_extension_compact R XT (@metric_hausdorff R XT) U hUo f hf.
have [v [hv hFv]]:=nu_compact_lipschitz_approximation hF he.
exists v; split=>// y.
by have:=hFv (set_val y); rewrite open_extensionE.
Qed.

End NuLipschitzDensity.
