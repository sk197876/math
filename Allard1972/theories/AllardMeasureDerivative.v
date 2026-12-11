(** Allard (1972), 2.6(3), printed p. 426; blueprint al:2.6(3) and
    rem:2.6(3).  If [r |-> mu_r] is a nondecreasing family of Radon measures
    on X, then for L^1 almost all r there is a Radon measure mu'(r) on X with
    mu'(r)(f) = lim_(h -> 0) h^-1 (mu_(r + h)(f) - mu_r(f)) for f in K(X).
    The proof follows blueprint al:2.6(3): by monotonicity of the family the
    difference quotients of f and of its approximations g_i from blueprint
    new:countable_dense differ by at most i^-1 times the difference quotient
    of l_j. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals ereal topology normedtype lra.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  RadonMeasureUP FunctionLatticeUP FunctionLatticeLaws CompactSupportFunctionUP
  CompactSupportFunctionLattice CompactSupportUniformBound RadonBorelRegularity
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  PuncturedRealLinearLimits RealDerivativeOrder LebesgueScalarMeasure
  MonotoneStieltjesDifferentiation.
From Allard Require Import AllardMeasuresUP AllardMeasures AllardRadonMeasures
  AllardWeakTopology AllardWeakConvergence AllardCountableDense.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RealAbsolute.
Variable R : realType.

(** Source for [real_abs_le]: supporting the elementary equivalence
    |a| <= c iff -c <= a <= c on the real line. *)
Lemma real_abs_le (a c : R) : `|a| <= c <-> - c <= a /\ a <= c.
Proof. by rewrite ler_norml; split=> [/andP [-> ->]|[-> ->]]. Qed.

(** Source for [real_abs_lt]: supporting the elementary equivalence
    |a| < c iff -c < a < c on the real line. *)
Lemma real_abs_lt (a c : R) : `|a| < c <-> - c < a /\ a < c.
Proof. by rewrite ltr_norml; split=> [/andP [-> ->]|[-> ->]]. Qed.

End RealAbsolute.

Section MeasureComparison.
Variable R : realType.
Variable X : topologicalType.
Local Notation K := (@compactly_supported_continuous_functions R X).

(** Source for [radon_value_sub]: supporting mu(f - g) = mu(f) - mu(g) for
    f, g in K(X), blueprint rem:2.6(2). *)
Lemma radon_value_sub (mu : set X -> \bar R) (f g : X -> R) :
  is_measure mu -> is_radon_measure mu -> K f -> K g ->
  radon_value mu (fun x => f x - g x) = radon_value mu f - radon_value mu g.
Proof.
move=> hm hr hf hg; have hg' := compactly_supported_real_scale (-1) hg.
have -> : (fun x => f x - g x) = (fun x => f x + -1 * g x).
  by apply: funext=> x; rewrite mulN1r.
by rewrite radon_value_add // radon_value_scale // mulN1r.
Qed.

(** Source for [radon_value_measure_mono]: supporting, in blueprint
    al:2.6(3), nonnegativity of mu_s - mu_r on nonnegative members of K(X):
    if mu(A) <= nu(A) for every A, then mu(f) <= nu(f) for f >= 0 in K(X).
    With the layers g_j = inf {f - inf {f, j h}, h} of f one has
    mu(g_(j + 1)) <= h mu{f > (j + 1) h} <= h nu{f > (j + 1) h} <= nu(g_j),
    hence mu(f) <= nu(f) + h mu(spt f) for every h > 0. *)
Lemma radon_value_measure_mono (mu nu : set X -> \bar R) (f : X -> R) :
  is_measure mu -> is_radon_measure mu -> is_measure nu ->
    is_radon_measure nu ->
  (forall A, (mu A <= nu A)%E) -> K f -> (forall x, 0 <= f x) ->
  radon_value mu f <= radon_value nu f.
Proof.
move=> hm hr hn hs hmn hf hf0.
have hL := @compactly_supported_continuous_functions_lattice R X.
have hfc : continuous (f : X -> R) := hf.1.
have [M0 [hM00 hM0]] := compact_support_uniform_bound hf.
pose M := M0 + 1.
have hM : 0 < M by rewrite /M; lra.
have hfM x : f x <= M by have := hM0 x; have := ler_norm (f x); rewrite /M; lra.
pose S := real_function_support f.
have hSc : compact S := hf.2.
have hSfin : (mu S < +oo)%E := radon_compact_finite hr hSc.
have hSs : mu S = (fine (mu S))%:E.
  by rewrite fineK // ge0_fin_numE // (measure_nonnegative hm).
pose s := fine (mu S).
have hs0 : 0 <= s by rewrite -lee_fin -hSs (measure_nonnegative hm).
apply/ler_addgt0Pr=> e he.
have hx0 : 0 <= M * (s + 1) / e.
  by apply: divr_ge0; [apply: mulr_ge0; [exact: ltW | lra] | exact: ltW].
have [m hm1] : exists m : nat, M * (s + 1) / e < m%:R.
  by exists (Num.Def.archi_bound (M * (s + 1) / e)); exact: archi_boundP hx0.
have hm0 : 0 < m%:R :> R by exact: le_lt_trans hx0 hm1.
pose h := M / m%:R.
have hh0 : 0 < h by rewrite /h divr_gt0.
have hmh : m%:R * h = M by rewrite /h mulrC divfK // gt_eqF.
have hhs : h * (s + 1) < e.
  move: hm1; rewrite ltr_pdivrMr // => hm1.
  by rewrite /h mulrAC ltr_pdivrMr // (mulrC e).
pose g j := fun x => allard_layer h j (f x).
have hg j : K (g j).
  have ht : 0 <= j%:R * h by rewrite mulr_ge0 // ltW.
  have h1 : K (fun x => Order.min (f x) (j%:R * h)) :=
    @function_lattice_truncation R X K hL _ f ht hf.
  have h2 : K (fun x => f x - Order.min (f x) (j%:R * h)).
    apply: (@function_lattice_ordered_difference R X K hL _ f h1 hf)=> x.
    by rewrite ge_min lexx.
  exact: (@function_lattice_truncation R X K hL h _ (ltW hh0) h2).
have hsum k : (forall x, f x <= k%:R * h) ->
  (fun x => \sum_(0 <= j < k) g j x) = f.
  move=> hk; apply: funext=> x; rewrite /g allard_layer_sum //.
  by apply/min_idPl; exact: hk x.
have hfm x : f x <= m%:R * h by rewrite hmh.
have hfm1 x : f x <= m.+1%:R * h.
  by apply: (le_trans (hfm x)); rewrite ler_pM2r // ler_nat.
have e1 : radon_value nu f = \sum_(0 <= j < m) radon_value nu (g j).
  by rewrite -{1}(hsum m hfm) radon_value_sum.
have e2 : radon_value mu f =
  radon_value mu (g 0%N) + \sum_(0 <= j < m) radon_value mu (g j.+1).
  by rewrite -{1}(hsum m.+1 hfm1) radon_value_sum // big_nat_recl.
have hlay j : radon_value mu (g j.+1) <= radon_value nu (g j).
  pose G := [set x | j.+1%:R * h < f x].
  have hGo : open G.
    apply: (@open_comp _ _ f [set t : R | j.+1%:R * h < t]);
      last exact: open_gt.
    by move=> x _; exact: hfc x.
  have h1 : ((radon_value mu (g j.+1))%:E <= h%:E * mu G)%E.
    apply: (radon_value_le_measure hm hr (hg j.+1)
      (radon_open_measurable hr hGo) (ltW hh0)).
    + by move=> x; exact: allard_layer_le.
    + move=> x hx; have hfx : f x <= j.+1%:R * h by rewrite leNgt; apply/negP.
      rewrite /g (allard_layer_bottom (ltW hh0) hfx); exact: lexx.
  have h2 : (h%:E * nu G <= (radon_value nu (g j))%:E)%E.
    apply: (radon_value_ge_measure hn hs (hg j)
      (radon_open_measurable hs hGo) (ltW hh0)).
    + move=> x hx; rewrite /g (allard_layer_top hh0 (ltW hx)); exact: lexx.
    + by move=> x; exact: allard_layer_ge0.
  have h3 : (h%:E * mu G <= h%:E * nu G)%E.
    by apply: lee_wpmul2l; [rewrite lee_fin; exact: ltW | exact: hmn].
  by have := le_trans h1 (le_trans h3 h2); rewrite lee_fin.
have hzero : radon_value mu (g 0%N) <= h * s.
  have h4 : ((radon_value mu (g 0%N))%:E <= h%:E * mu S)%E.
    apply: (radon_value_le_measure hm hr (hg 0%N)
      (radon_compact_measurable hm hr hSc) (ltW hh0)).
    + by move=> x; exact: allard_layer_le.
    + move=> x hx; have hfx : f x <= 0%:R * h.
        by rewrite (real_function_zero_off_support hx) mul0r.
      rewrite /g (allard_layer_bottom (ltW hh0) hfx); exact: lexx.
  by move: h4; rewrite hSs -EFinM lee_fin.
have hsl : \sum_(0 <= j < m) radon_value mu (g j.+1) <=
  \sum_(0 <= j < m) radon_value nu (g j).
  by apply: ler_sum_nat=> j _; exact: hlay j.
have hs1 : h * s <= h * (s + 1) by rewrite ler_pM2l //; lra.
rewrite e1 e2; lra.
Qed.

End MeasureComparison.

Section DifferenceQuotients.
Variable R : realType.
Variable X : topologicalType.

(** Source for [allard_difference_quotient]: supporting the difference
    quotients h^-1 (mu_(r + h)(f) - mu_r(f)) of Allard 2.6(3), p. 426,
    written Delta_h(f) in blueprint al:2.6(3). *)
Definition allard_difference_quotient (mu_ : R -> set X -> \bar R) (r : R)
  (f : X -> R) (h : R) : R :=
  (radon_value (mu_ (r + h)) f - radon_value (mu_ r) f) / h.

End DifferenceQuotients.

Section MeasureDerivative.
Variable R : realType.
Variable X : metricType R.
Variable Q : set X.
Hypothesis hQc : countable Q.
Hypothesis hQd : dense Q.
Hypothesis hlc : locally_compact [set: X].
Variable mu_ : R -> set X -> \bar R.
Hypothesis hmu : forall r, is_allard_radon_measure (mu_ r).
Hypothesis hmono : forall (r s : R) (A : set X), r < s ->
  (mu_ r A <= mu_ s A)%E.
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation q := (@allard_difference_quotient R X mu_).

Let hFed (nu : set X -> \bar R) :
  is_allard_radon_measure nu -> is_measure nu /\ is_radon_measure nu.
Proof.
move=> hnu; exact: (@allard_2_6_2_allard_to_federer R X Q nu hQc hQd hlc hnu).
Qed.

(** Source for [allard_family_mono]: supporting, in blueprint al:2.6(3),
    monotonicity of [r |-> mu_r(f)] for f >= 0 in K(X). *)
Lemma allard_family_mono (f : X -> R) : K f -> (forall x, 0 <= f x) ->
  forall a b : R, a <= b -> radon_value (mu_ a) f <= radon_value (mu_ b) f.
Proof.
move=> hf hf0 a b; rewrite le_eqVlt=> /orP [/eqP -> | hab]; first exact: lexx.
have [hma hra] := hFed (hmu a); have [hmb hrb] := hFed (hmu b).
exact: (radon_value_measure_mono hma hra hmb hrb (fun A => hmono A hab) hf hf0).
Qed.

(** Source for [allard_family_ae]: supporting, in blueprint al:2.6(3), the
    finite derivative of [r |-> mu_r(f)] at L^1 almost all r, Federer
    2.9.19: mu_r(f) = mu_r(sup {f, 0}) - mu_r(sup {-f, 0}) is the
    difference of two nondecreasing functions of r. *)
Lemma allard_family_ae (f : X -> R) : K f ->
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set r | exists v, has_real_curve_derivative
      (fun s => radon_value (mu_ s) f) r v].
Proof.
move=> hf.
have hL := @compactly_supported_continuous_functions_lattice R X.
have hfp : K (fun x => Order.max (f x) 0) :=
  function_lattice_positive_part hL hf.
have hfn : K (fun x => Order.max (- f x) 0) :=
  function_lattice_negative_part hL hf.
have hfp0 : forall x, 0 <= Order.max (f x) 0
  by move=> x; rewrite le_max lexx orbT.
have hfn0 : forall x, 0 <= Order.max (- f x) 0
  by move=> x; rewrite le_max lexx orbT.
have hsplit s : radon_value (mu_ s) f =
  radon_value (mu_ s) (fun x => Order.max (f x) 0) -
    radon_value (mu_ s) (fun x => Order.max (- f x) 0).
  have [hm hr] := hFed (hmu s).
  rewrite -radon_value_sub //; congr radon_value; apply: funext=> x.
  by case: (leP (f x) 0)=> hc1; case: (leP (- f x) 0)=> hc2; lra.
have hP := monotone_real_derivative_exists_ae (allard_family_mono hfp hfp0).
have hN := monotone_real_derivative_exists_ae (allard_family_mono hfn hfn0).
have hPN := measure_almost_everywhere_and (lebesgue_scalar_is_measure R) hP hN.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hPN).
move=> r [[v [_ hv]] [w [_ hw]]]; exists (v - w).
have := has_real_curve_derivative_subtract hv hw.
have -> // : (fun t => radon_value (mu_ t) (fun x => Order.max (f x) 0) -
    radon_value (mu_ t) (fun x => Order.max (- f x) 0)) =
      (fun s => radon_value (mu_ s) f).
by apply: funext=> s; rewrite hsplit.
Qed.

(** Source for [allard_quot_add]: supporting additivity of the difference
    quotients Delta_h on K(X), blueprint al:2.6(3). *)
Lemma allard_quot_add r h (f g : X -> R) : K f -> K g ->
  q r (fun x => f x + g x) h = q r f h + q r g h.
Proof.
move=> hf hg; have [hm1 hr1] := hFed (hmu (r + h));
have [hm0 hr0] := hFed (hmu r).
by rewrite /allard_difference_quotient !radon_value_add // -mulrDl;
  congr (_ * _); lra.
Qed.

(** Source for [allard_quot_scale]: supporting homogeneity of the
    difference quotients Delta_h on K(X), blueprint al:2.6(3). *)
Lemma allard_quot_scale r h (c : R) (f : X -> R) : K f ->
  q r (fun x => c * f x) h = c * q r f h.
Proof.
move=> hf; have [hm1 hr1] := hFed (hmu (r + h)); have [hm0 hr0] := hFed (hmu r).
by rewrite /allard_difference_quotient !radon_value_scale // -mulrBr mulrA.
Qed.

(** Source for [allard_quot_sub]: supporting Delta_h(f - g) =
    Delta_h(f) - Delta_h(g) on K(X), blueprint al:2.6(3). *)
Lemma allard_quot_sub r h (f g : X -> R) : K f -> K g ->
  q r (fun x => f x - g x) h = q r f h - q r g h.
Proof.
move=> hf hg; have [hm1 hr1] := hFed (hmu (r + h));
have [hm0 hr0] := hFed (hmu r).
by rewrite /allard_difference_quotient !radon_value_sub // -mulrBl;
  congr (_ * _); lra.
Qed.

(** Source for [allard_quot_ge0]: supporting, in blueprint al:2.6(3),
    nonnegativity of Delta_h on nonnegative members of K(X): the measure
    +-(mu_(r + h) - mu_r), with the sign of h, is nonnegative. *)
Lemma allard_quot_ge0 r h (f : X -> R) :
  K f -> (forall x, 0 <= f x) -> h != 0 -> 0 <= q r f h.
Proof.
move=> hf hf0 hh; rewrite /allard_difference_quotient.
case: (ltrP 0 h)=> hh0.
- apply: divr_ge0; last exact: ltW.
  by rewrite subr_ge0; apply: allard_family_mono=> //; lra.
- have hhn : h < 0 by rewrite lt_neqAle hh hh0.
  apply: mulr_le0; last by rewrite invr_le0 ltW.
  by rewrite subr_le0; apply: allard_family_mono=> //; lra.
Qed.

(** Source for [allard_quot_le]: supporting, in blueprint al:2.6(3),
    monotonicity of Delta_h on K(X). *)
Lemma allard_quot_le r h (f g : X -> R) :
  K f -> K g -> (forall x, f x <= g x) -> h != 0 ->
  q r f h <= q r g h.
Proof.
move=> hf hg hfg hh.
have hd : K (fun x => g x - f x) := allard_K_sub hg hf.
have h0 : forall x, 0 <= g x - f x by move=> x; rewrite subr_ge0.
have := @allard_quot_ge0 r h _ hd h0 hh; rewrite allard_quot_sub //; lra.
Qed.

(** Source for [allard_derivative_exists]: supporting the existence of
    lim_(h -> 0) Delta_h(f) in blueprint al:2.6(3).  If Delta_h(l) and
    Delta_h(g_i) converge, l >= 0, |f - g_i| <= c_i l and the numbers
    c_i >= 0 become arbitrarily small, then
    |Delta_h(f) - Delta_h(g_i)| <= c_i Delta_h(l); with a_i and lambda the
    limits of Delta_h(g_i) and Delta_h(l), the number
    inf {a_i + c_i lambda : i} is the limit of Delta_h(f). *)
Lemma allard_derivative_exists r (f l : X -> R) (g : nat -> X -> R)
  (c : nat -> R) :
  K f -> K l -> (forall x, 0 <= l x) -> (forall i, K (g i)) ->
  (forall i, 0 <= c i) -> (forall e, 0 < e -> exists i, c i < e) ->
  (exists v, punctured_real_limit (q r l) v) ->
  (forall i, exists v, punctured_real_limit (q r (g i)) v) ->
  (forall i x, `|f x - g i x| <= c i * l x) ->
  exists L, punctured_real_limit (q r f) L.
Proof.
move=> hf hl hl0 hg hc0 hcs [lam hlam] hga hfg.
have hL := @compactly_supported_continuous_functions_lattice R X.
have [a ha] := choice hga.
have hlam0 : 0 <= lam.
  apply: (punctured_real_limit_order (punctured_real_constant_limit 0)
    hlam)=> h hh.
  exact: (@allard_quot_ge0 r h l hl hl0 hh).
have hcomb i (b : R) h :
    q r (fun x => g i x + b * l x) h = q r (g i) h + b * q r l h.
  by rewrite allard_quot_add ?allard_quot_scale //;
    exact: compactly_supported_real_scale.
have hbound i h : h != 0 -> `|q r f h - q r (g i) h| <= c i * q r l h.
  move=> hh.
  have hK (b : R) : K (fun x => g i x + b * l x).
    exact: (@function_lattice_add R X K hL (g i) (fun x => b * l x) (hg i)
      (compactly_supported_real_scale b hl)).
  have h1 : q r f h <= q r (fun x => g i x + c i * l x) h.
    apply: allard_quot_le=> // x.
    by have /real_abs_le [_ h2] := hfg i x; lra.
  have h2 : q r (fun x => g i x + - c i * l x) h <= q r f h.
    apply: allard_quot_le=> // x.
    by have /real_abs_le [h2 _] := hfg i x; lra.
  rewrite hcomb in h1; rewrite hcomb in h2.
  by apply/real_abs_le; split; lra.
have hcmp i k : a i <= a k + (c k + c i) * lam.
  have hv := punctured_real_limit_add (ha k)
    (@punctured_real_limit_scale R _ _ (c k + c i) hlam).
  apply: (punctured_real_limit_order (ha i) hv)=> h hh /=.
  have /real_abs_le [h1 h2] := hbound i h hh;
  have /real_abs_le [h3 h4] := hbound k h hh.
  lra.
pose E := [set a i + c i * lam | i in [set: nat]].
have hE0 : E !=set0 by exists (a 0%N + c 0%N * lam), 0%N.
have hElb i : lbound E (a i - c i * lam).
  by move=> _ [k _ <-]; have := hcmp i k; lra.
have hEh : has_lbound E by exists (a 0%N - c 0%N * lam); exact: hElb 0%N.
have hinf1 i : inf E <= a i + c i * lam by apply: (ge_inf hEh); exists i.
have hinf2 i : a i - c i * lam <= inf E := lb_le_inf hE0 (hElb i).
exists (inf E)=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have hp : 0 < 2 * (2 * lam + 1) by lra.
have he4 : 0 < e / (2 * (2 * lam + 1)) by rewrite divr_gt0.
have [i hi] := hcs _ he4.
have hci : c i * (2 * lam + 1) < e / 2.
  by move: hi; rewrite ltr_pdivlMr // => hi; lra.
have [d1 [hd1 hB1]] := ha i (e / 2) he2.
have [d2 [hd2 hB2]] := hlam 1 ltr01.
exists (Order.min d1 d2); split; first by rewrite lt_min hd1 hd2.
move=> h /andP [hh0 hhd].
have hh : h != 0 by rewrite -normr_gt0.
have hhd1 : 0 < `|h| < d1 by rewrite hh0 (lt_le_trans hhd) // ge_min lexx.
have hhd2 : 0 < `|h| < d2 by rewrite hh0 (lt_le_trans hhd) // ge_min lexx orbT.
have h1 := hB1 h hhd1; have h2 := hB2 h hhd2; have h3 := hbound i h hh.
have h4 := hinf1 i; have h5 := hinf2 i.
move: h1 h2 h3=> /real_abs_lt [h1 h1'] /real_abs_lt [h2 h2']
  /real_abs_le [h3 h3'].
have h6 : c i * q r l h <= c i * (lam + 1) by apply: ler_wpM2l=> //; lra.
by apply/real_abs_lt; split; lra.
Qed.

(** Source for [allard_2_6_3]: Allard 2.6(3), p. 426: if for each real r a
    Radon measure mu_r on X is given with mu_r(A) <= mu_s(A) whenever
    A is a subset of X and r < s, then for L^1 almost all r there is a Radon
    measure mu'(r) on X with
    mu'(r)(f) = lim_(h -> 0) h^-1 (mu_(r + h)(f) - mu_r(f)) for f in K(X).
    The proof follows blueprint al:2.6(3) and rem:2.6(3). *)
Theorem allard_2_6_3 :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r : R | exists nu,
    is_allard_radon_measure nu /\ forall f, K f ->
      punctured_real_limit
        (fun h => (radon_value (mu_ (r + h)) f - radon_value (mu_ r) f) / h)
        (radon_value nu f)].
Proof.
have hL := @compactly_supported_continuous_functions_lattice R X.
have [l [D [hDc hDK hDl hl01 happ]]] := new_countable_dense hQc hQd hlc.
pose E := \bigcap_(g in D)
  [set r | exists v, has_real_curve_derivative
    (fun s => radon_value (mu_ s) g) r v].
have hE : measure_almost_everywhere (@lebesgue_scalar_measure R) E.
  apply: (measure_almost_everywhere_countable (lebesgue_scalar_is_measure R)
    hDc)=> g hg.
  exact: allard_family_ae (hDK g hg).
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _
  hE)=> r hrE.
have hder : forall f, K f -> exists L, punctured_real_limit (q r f) L.
  move=> f hf; have [j [g [hgD hfg]]] := happ f hf.
  have hc0 : forall i, 0 <= (i.+1%:R : R)^-1
    by move=> i; rewrite invr_ge0 ler0n.
  have hcs : forall e, 0 < e -> exists i, (i.+1%:R : R)^-1 < e.
    move=> e he; have he2 : 0 < e / 2 by rewrite divr_gt0.
    have [n hn] := allard_tent_radius_small he2; exists n.
    apply: le_lt_trans hn _; rewrite /allard_tent_radius.
    by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
  have hl0 : forall x, 0 <= l j x by move=> x; have /andP [] := hl01 j x.
  exact: (@allard_derivative_exists r f (l j) g (fun i => (i.+1%:R : R)^-1) hf
    (hDK _ (hDl j)) hl0 (fun i => hDK _ (hgD i)) hc0 hcs (hrE _ (hDl j))
    (fun i => hrE _ (hgD i)) hfg).
pose T (f : X -> R) : R :=
  match pselect (exists L, punctured_real_limit (q r f) L) with
  | left h => projT1 (cid h)
  | right _ => 0
  end.
have hT f : K f -> punctured_real_limit (q r f) (T f).
  move=> hf; rewrite /T; case: pselect=> [h|hn]; first exact: projT2 (cid h).
  by exfalso; apply: hn; exact: hder f hf.
have hTadd : forall f g, K f -> K g -> T (fun x => f x + g x) = T f + T g.
  move=> f g hf hg.
  apply: (punctured_real_limit_unique (hT _ (function_lattice_add hL hf hg))).
  apply: (punctured_real_limit_congr _
    (punctured_real_limit_add (hT f hf) (hT g hg)))=> h _.
  by rewrite allard_quot_add.
have hTscale : forall c f, K f -> T (fun x => c * f x) = c * T f.
  move=> c f hf.
  apply: (punctured_real_limit_unique
    (hT _ (compactly_supported_real_scale c hf))).
  apply: (punctured_real_limit_congr _
    (@punctured_real_limit_scale R _ _ c (hT f hf)))=> h _.
  by rewrite allard_quot_scale.
have hTpos : forall f, K f -> (forall x, 0 <= f x) -> 0 <= T f.
  move=> f hf hf0.
  apply: (punctured_real_limit_order (punctured_real_constant_limit 0)
    (hT f hf))=> h hh.
  exact: (@allard_quot_ge0 r h f hf hf0 hh).
have [nu [hnu hval]] :=
  allard_radon_value_representation hlc hTadd hTscale hTpos.
by exists nu; split=> // f hf; rewrite hval //; exact: hT f hf.
Qed.

End MeasureDerivative.
