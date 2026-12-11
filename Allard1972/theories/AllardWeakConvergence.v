(** Allard (1972), 2.6(2)(c)(d), printed p. 425; blueprint al:2.6(2)(a)(c)
    and (d).  Weak convergence of Radon measures is characterised by the
    lower semicontinuity of the measures of open sets and the upper
    semicontinuity of the measures of compact sets; under weak convergence
    the measures of a set with compact closure and null boundary converge.
    The reverse implication of (c) is proved with finitely many layers
    of a nonnegative function instead of Fubini's theorem and Fatou's
    lemma. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology normedtype sequences lra.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit RadonMeasureUP FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice CompactOpenContentUP
  ExtendedRealBoundsUP CompactSupportUniformBound CompactCutoffUP LocalizedCompactCutoffUP
  LocalizedCompactCutoff RadonBorelRegularity RealMetricBackground.
From Allard Require Import AllardMeasuresUP AllardMeasures AllardRadonMeasures AllardWeakTopology
  AllardExtendedLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Layers.
Variable R : realType.

(** Source for [allard_layer]: supporting the layers of the proof route of
    blueprint al:2.6(2)(a)(c): the j-th layer of height h of a number y is
    inf {y - inf {y, j h}, h}. *)
Definition allard_layer (h : R) (j : nat) (y : R) : R :=
  Order.min (y - Order.min y (j%:R * h)) h.

(** Source for [allard_layer_ge0]: supporting nonnegativity of the layers. *)
Lemma allard_layer_ge0 h j y : 0 < h -> 0 <= allard_layer h j y.
Proof.
move=> hh; rewrite /allard_layer; set t := j%:R * h.
case: (leP y t)=> hy.
- by case: (leP (y - y) h)=> hz; lra.
- by case: (leP (y - t) h)=> hz; lra.
Qed.

(** Source for [allard_layer_le]: supporting the bound of the layers by
    their height. *)
Lemma allard_layer_le h j y : allard_layer h j y <= h.
Proof.
rewrite /allard_layer; set t := j%:R * h.
by case: (leP (y - Order.min y t) h)=> hz; lra.
Qed.

(** Source for [allard_layer_top]: supporting the value h of the j-th layer
    where y >= (j + 1) h. *)
Lemma allard_layer_top h j y : 0 < h -> (j.+1)%:R * h <= y -> allard_layer h j y = h.
Proof.
move=> hh; have e : (j.+1)%:R * h = j%:R * h + h by rewrite -addn1 natrD mulrDl mul1r.
rewrite e /allard_layer; set t := j%:R * h=> hy.
case: (leP y t)=> hyt; first by lra.
by case: (leP (y - t) h)=> hz; lra.
Qed.

(** Source for [allard_layer_bottom]: supporting the value 0 of the j-th
    layer where y <= j h. *)
Lemma allard_layer_bottom h j y : 0 <= h -> y <= j%:R * h -> allard_layer h j y = 0.
Proof.
move=> hh; rewrite /allard_layer; set t := j%:R * h=> hy.
case: (leP y t)=> hyt; last by lra.
by case: (leP (y - y) h)=> hz; lra.
Qed.

(** Source for [allard_layer_sum]: supporting the layer decomposition
    sum_(j < k) layer_j(y) = inf {y, k h} for y >= 0. *)
Lemma allard_layer_sum h k y : 0 < h -> 0 <= y ->
  \sum_(0 <= j < k) allard_layer h j y = Order.min y (k%:R * h).
Proof.
move=> hh hy; elim: k=> [|k ih].
- rewrite big_geq // mul0r; apply/esym/min_idPr; exact: hy.
- rewrite big_nat_recr //= ih /allard_layer.
  have e : (k.+1)%:R * h = k%:R * h + h by rewrite -addn1 natrD mulrDl mul1r.
  rewrite e; set t := k%:R * h.
  have ht : 0 <= t by rewrite /t mulr_ge0 // ltW.
  case: (leP y t)=> hyt.
  + by case: (leP (y - y) h)=> hz; case: (leP y (t + h))=> hw; lra.
  + by case: (leP (y - t) h)=> hz; case: (leP y (t + h))=> hw; lra.
Qed.

End Layers.

Section ExtendedProducts.
Variable R : realType.
Local Open Scope ereal_scope.

(** Source for [ereal_below_quotient]: supporting arithmetic of the extended
    real numbers: a <= h m implies (a - d) / h < m for h, d > 0. *)
Lemma ereal_below_quotient (a h d : R) (m : \bar R) :
  (0 < h)%R -> (0 < d)%R -> a%:E <= h%:E * m -> ((a - d) / h)%:E < m.
Proof.
move=> hh hd; case: m=> [r| |].
- rewrite -EFinM !lee_fin lte_fin ltr_pdivrMr // mulrC=> ha; lra.
- by move=> _; exact: ltry.
- by rewrite muleC gt0_mulNye ?lte_fin // leeNy_eq.
Qed.

(** Source for [ereal_above_quotient]: supporting arithmetic of the extended
    real numbers: h m <= a implies m < (a + d) / h for h, d > 0. *)
Lemma ereal_above_quotient (a h d : R) (m : \bar R) :
  (0 < h)%R -> (0 < d)%R -> h%:E * m <= a%:E -> m < ((a + d) / h)%:E.
Proof.
move=> hh hd; case: m=> [r| |].
- rewrite -EFinM !lee_fin lte_fin ltr_pdivlMr // mulrC=> ha; lra.
- by rewrite muleC gt0_mulye ?lte_fin // leye_eq.
- by move=> _; exact: ltNyr.
Qed.

(** Source for [ereal_product_lt]: supporting arithmetic of the extended
    real numbers: c < m and h m <= b imply h c < b for h > 0. *)
Lemma ereal_product_lt (b h c : R) (m : \bar R) :
  (0 < h)%R -> c%:E < m -> h%:E * m <= b%:E -> (h * c < b)%R.
Proof.
move=> hh; case: m=> [r| |].
- rewrite -EFinM lte_fin lee_fin=> hc hb.
  by apply: (lt_le_trans _ hb); rewrite ltr_pM2l.
- by rewrite muleC gt0_mulye ?lte_fin // leye_eq.
- by rewrite ltNge leNye.
Qed.

(** Source for [ereal_product_gt]: supporting arithmetic of the extended
    real numbers: m < c and b <= h m imply b < h c for h > 0. *)
Lemma ereal_product_gt (b h c : R) (m : \bar R) :
  (0 < h)%R -> m < c%:E -> b%:E <= h%:E * m -> (b < h * c)%R.
Proof.
move=> hh; case: m=> [r| |].
- rewrite -EFinM lte_fin lee_fin=> hc hb.
  by apply: (le_lt_trans hb); rewrite ltr_pM2l.
- by rewrite ltNge leey.
- by rewrite muleC gt0_mulNye ?lte_fin // leeNy_eq.
Qed.

End ExtendedProducts.

Section RadonValueSums.
Variable R : realType.
Variable X : topologicalType.
Local Notation K := (@compactly_supported_continuous_functions R X).

(** Source for [compactly_supported_sum]: supporting closure of K(X) under
    finite sums, Federer 2.5.1. *)
Lemma compactly_supported_sum (g : nat -> X -> R) (k : nat) :
  (forall j, K (g j)) -> K (fun x => \sum_(0 <= j < k) g j x).
Proof.
move=> hg; elim: k=> [|k ih].
- have -> : (fun x => \sum_(0 <= j < 0) g j x) = (fun _ : X => 0).
    by apply: funext=> x; rewrite big_geq.
  exact: compactly_supported_zero_function.
- have -> : (fun x => \sum_(0 <= j < k.+1) g j x) = (fun x => \sum_(0 <= j < k) g j x + g k x).
    by apply: funext=> x; rewrite big_nat_recr.
  exact: (@function_lattice_add R X K (@compactly_supported_continuous_functions_lattice R X)
    _ _ ih (hg k)).
Qed.

(** Source for [radon_value_sum]: supporting additivity of mu(f) over finite
    sums of members of K(X), blueprint rem:2.6(2). *)
Lemma radon_value_sum (mu : set X -> \bar R) (g : nat -> X -> R) (k : nat) :
  is_measure mu -> is_radon_measure mu -> (forall j, K (g j)) ->
  radon_value mu (fun x => \sum_(0 <= j < k) g j x) = \sum_(0 <= j < k) radon_value mu (g j).
Proof.
move=> hm hr hg; elim: k=> [|k ih].
- have -> : (fun x => \sum_(0 <= j < 0) g j x) = (fun _ : X => 0).
    by apply: funext=> x; rewrite big_geq.
  by rewrite big_geq // radon_value_zero.
- have -> : (fun x => \sum_(0 <= j < k.+1) g j x) = (fun x => \sum_(0 <= j < k) g j x + g k x).
    by apply: funext=> x; rewrite big_nat_recr.
  rewrite big_nat_recr //= -ih.
  exact: radon_value_add hm hr (compactly_supported_sum k hg) (hg k).
Qed.

End RadonValueSums.

Section WeakConvergence.
Variable R : realType.
Variable X : metricType R.
Variable D : set X.
Hypothesis hDc : countable D.
Hypothesis hDd : dense D.
Hypothesis hlc : locally_compact [set: X].
Local Notation K := (@compactly_supported_continuous_functions R X).

Let hh : hausdorff_space X := @metric_hausdorff R X.

Let hFed (nu : set X -> \bar R) : is_allard_radon_measure nu -> is_measure nu /\ is_radon_measure nu.
Proof. move=> hnu; exact: (@allard_2_6_2_allard_to_federer R X D nu hDc hDd hlc hnu). Qed.

(** Source for [allard_weak_cvg_nonnegative]: blueprint al:2.6(2)(a)(c),
    reverse implication for a nonnegative f in K(X).  With the layers
    g_j = inf {f - inf {f, j h}, h} one has f = sum_j g_j,
    h 1{f > (j + 1) h} <= g_j <= h 1{f > j h}, and the sets {f > t} are
    open, the sets {f >= t} with t > 0 compact.  Hence
    mu(f) - h mu(spt f) <= liminf mu_i(f) and
    limsup mu_i(f) <= mu(f) + h mu(spt f) for every h > 0. *)
Lemma allard_weak_cvg_nonnegative (mu_ : nat -> set X -> \bar R) (mu : set X -> \bar R) (f : X -> R) :
  (forall i, is_allard_radon_measure (mu_ i)) -> is_allard_radon_measure mu ->
  (forall G, open G -> (mu G <= limn_einf (fun i => mu_ i G))%E) ->
  (forall C, compact C -> (limn_esup (fun i => mu_ i C) <= mu C)%E) ->
  K f -> (forall x, 0 <= f x) ->
  (fun i => radon_value (mu_ i) f) @ \oo --> radon_value mu f.
Proof.
move=> hmu_ hmu hopen hcomp hf hf0.
have [hm hr] := hFed hmu.
have hm_ i : is_measure (mu_ i) := (hFed (hmu_ i)).1.
have hr_ i : is_radon_measure (mu_ i) := (hFed (hmu_ i)).2.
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
(* the estimates for a given e > 0 *)
have key e : 0 < e -> \forall i \near \oo,
    radon_value mu f - e < radon_value (mu_ i) f /\ radon_value (mu_ i) f < radon_value mu f + e.
  move=> he.
  have hx0 : 0 <= M * (s + 1) * 2 / e.
    apply: divr_ge0; last exact: ltW.
    apply: mulr_ge0; last by lra.
    by apply: mulr_ge0; [exact: ltW | lra].
  have [m hm1] : exists m : nat, M * (s + 1) * 2 / e < m%:R .
    by exists (Num.Def.archi_bound (M * (s + 1) * 2 / e)); exact: archi_boundP hx0.
  have hm0 : 0 < m%:R :> R by exact: le_lt_trans hx0 hm1.
  pose h := M / m%:R.
  have hh0 : 0 < h by rewrite /h divr_gt0.
  have hmh : m%:R * h = M by rewrite /h mulrC divfK // gt_eqF.
  have hhs : h * (s + 1) < e / 2.
    move: hm1; rewrite ltr_pdivrMr // /h=> hm1.
    rewrite mulrAC ltr_pdivrMr //.
    have -> : e / 2 * m%:R = m%:R * e / 2 by rewrite mulrAC (mulrC e).
    by move: (M * (s + 1)) (m%:R * e) hm1=> P Q hPQ; lra.
  pose d := e / 2 / m%:R.
  have hd0 : 0 < d by rewrite /d !divr_gt0.
  have hmd : \sum_(0 <= j < m) d = e / 2.
    by rewrite sumr_const_nat subn0 /d -(mulr_natr (e / 2 / m%:R)) divfK // gt_eqF.
  pose g j := fun x => allard_layer h j (f x).
  have hg j : K (g j).
    have ht : 0 <= j%:R * h by rewrite mulr_ge0 // ltW.
    have h1 : K (fun x => Order.min (f x) (j%:R * h)) :=
      @function_lattice_truncation R X K hL _ f ht hf.
    have h2 : K (fun x => f x - Order.min (f x) (j%:R * h)).
      apply: (@function_lattice_ordered_difference R X K hL _ f h1 hf)=> x.
      by rewrite ge_min lexx.
    exact: (@function_lattice_truncation R X K hL h _ (ltW hh0) h2).
  have hsum k : (forall x, f x <= k%:R * h) -> (fun x => \sum_(0 <= j < k) g j x) = f.
    move=> hk; apply: funext=> x; rewrite /g allard_layer_sum //.
    by apply/min_idPl; exact: hk x.
  have hfm x : f x <= m%:R * h by rewrite hmh.
  have hfm1 x : f x <= m.+1%:R * h.
    by apply: (le_trans (hfm x)); rewrite ler_pM2r // ler_nat.
  have hE1 nu : is_measure nu -> is_radon_measure nu ->
      radon_value nu f = \sum_(0 <= j < m) radon_value nu (g j).
    by move=> hn hs; rewrite -{1}(hsum m hfm) radon_value_sum.
  have hE2 nu : is_measure nu -> is_radon_measure nu ->
      radon_value nu f = radon_value nu (g 0%N) + \sum_(0 <= j < m) radon_value nu (g j.+1).
    by move=> hn hs; rewrite -{1}(hsum m.+1 hfm1) radon_value_sum // big_nat_recl.
  (* the lower estimates of the layers through the open sets {f > (j + 1) h} *)
  have hlow j : \forall i \near \oo, radon_value mu (g j.+1) - d < radon_value (mu_ i) (g j).
    pose G := [set x | j.+1%:R * h < f x].
    have hGo : open G.
      apply: (@open_comp _ _ f [set t : R | j.+1%:R * h < t]); last exact: open_gt.
      by move=> x _; exact: hfc x.
    have h1 : ((radon_value mu (g j.+1))%:E <= h%:E * mu G)%E.
      apply: (radon_value_le_measure hm hr (hg j.+1) (radon_open_measurable hr hGo) (ltW hh0)).
      + by move=> x; exact: allard_layer_le.
      + move=> x hx; have hfx : f x <= j.+1%:R * h by rewrite leNgt; apply/negP.
        rewrite /g (allard_layer_bottom (ltW hh0) hfx); exact: lexx.
    have h2 := ereal_below_quotient hh0 hd0 h1.
    have h3 := limn_einf_gt (lt_le_trans h2 (hopen G hGo)).
    apply: filterS h3=> i hi.
    have h4 : (h%:E * mu_ i G <= (radon_value (mu_ i) (g j))%:E)%E.
      apply: (radon_value_ge_measure (hm_ i) (hr_ i) (hg j)
        (radon_open_measurable (hr_ i) hGo) (ltW hh0)).
      + move=> x hx; rewrite /g (allard_layer_top hh0 (ltW hx)); exact: lexx.
      + by move=> x; exact: allard_layer_ge0.
    have := ereal_product_lt hh0 hi h4.
    by rewrite mulrC divfK // gt_eqF.
  (* the upper estimates of the layers through the compact sets {f >= (j + 1) h} *)
  have hup j : \forall i \near \oo, radon_value (mu_ i) (g j.+1) < radon_value mu (g j) + d.
    pose C := [set x | j.+1%:R * h <= f x].
    have hCcl : closed C.
      apply: (@preimage_closed _ _ f [set t : R | j.+1%:R * h <= t]); last exact: closed_ge.
      by move=> x _; exact: hfc x.
    have hCS : C `<=` S.
      move=> x hx; apply: subset_closure=> /= hfx.
      have : 0 < j.+1%:R * h by rewrite mulr_gt0 // ltr0n.
      by move: hx; rewrite /C /= hfx; lra.
    have hCc : compact C := subclosed_compact hCcl hSc hCS.
    have h1 : (h%:E * mu C <= (radon_value mu (g j))%:E)%E.
      apply: (radon_value_ge_measure hm hr (hg j) (radon_compact_measurable hm hr hCc) (ltW hh0)).
      + move=> x hx; rewrite /g (allard_layer_top hh0 hx); exact: lexx.
      + by move=> x; exact: allard_layer_ge0.
    have h2 := ereal_above_quotient hh0 hd0 h1.
    have h3 := limn_esup_lt (le_lt_trans (hcomp C hCc) h2).
    apply: filterS h3=> i hi.
    have h4 : ((radon_value (mu_ i) (g j.+1))%:E <= h%:E * mu_ i C)%E.
      apply: (radon_value_le_measure (hm_ i) (hr_ i) (hg j.+1)
        (radon_compact_measurable (hm_ i) (hr_ i) hCc) (ltW hh0)).
      + by move=> x; exact: allard_layer_le.
      + move=> x hx; have hfx : f x <= j.+1%:R * h.
          by apply: ltW; rewrite ltNge; apply/negP.
        rewrite /g (allard_layer_bottom (ltW hh0) hfx); exact: lexx.
    have := ereal_product_gt hh0 hi h4.
    by rewrite mulrC divfK // gt_eqF.
  (* the first layer is controlled by the support *)
  have hzero_mu : radon_value mu (g 0%N) <= h * s.
    have h4 : ((radon_value mu (g 0%N))%:E <= h%:E * mu S)%E.
      apply: (radon_value_le_measure hm hr (hg 0%N) (radon_compact_measurable hm hr hSc) (ltW hh0)).
      + by move=> x; exact: allard_layer_le.
      + move=> x hx; have hfx : f x <= 0%:R * h.
          by rewrite (real_function_zero_off_support hx) mul0r.
        rewrite /g (allard_layer_bottom (ltW hh0) hfx); exact: lexx.
    by move: h4; rewrite hSs -EFinM lee_fin.
  have hzero : \forall i \near \oo, radon_value (mu_ i) (g 0%N) < h * (s + 1).
    have h2 : (mu S < (s + 1)%:E)%E by rewrite hSs lte_fin /s; lra.
    have h3 := limn_esup_lt (le_lt_trans (hcomp S hSc) h2).
    apply: filterS h3=> i hi.
    have h4 : ((radon_value (mu_ i) (g 0%N))%:E <= h%:E * mu_ i S)%E.
      apply: (radon_value_le_measure (hm_ i) (hr_ i) (hg 0%N)
        (radon_compact_measurable (hm_ i) (hr_ i) hSc) (ltW hh0)).
      + by move=> x; exact: allard_layer_le.
      + move=> x hx; have hfx : f x <= 0%:R * h.
          by rewrite (real_function_zero_off_support hx) mul0r.
        rewrite /g (allard_layer_bottom (ltW hh0) hfx); exact: lexx.
    exact: ereal_product_gt hh0 hi h4.
  have hlowall : \forall i \near \oo, forall j : 'I_m,
      radon_value mu (g j.+1) - d < radon_value (mu_ i) (g j).
    by apply: filter_forall=> j; exact: hlow j.
  have hupall : \forall i \near \oo, forall j : 'I_m,
      radon_value (mu_ i) (g j.+1) < radon_value mu (g j) + d.
    by apply: filter_forall=> j; exact: hup j.
  apply: filterS (filterI (filterI hlowall hupall) hzero)=> i [[hli hui] hzi].
  have hsl : \sum_(0 <= j < m) (radon_value mu (g j.+1) - d) <= \sum_(0 <= j < m) radon_value (mu_ i) (g j).
    apply: ler_sum_nat=> j /andP [_ hj]; apply: ltW; exact: hli (Ordinal hj).
  have hsu : \sum_(0 <= j < m) radon_value (mu_ i) (g j.+1) <= \sum_(0 <= j < m) (radon_value mu (g j) + d).
    apply: ler_sum_nat=> j /andP [_ hj]; apply: ltW; exact: hui (Ordinal hj).
  rewrite sumrB hmd in hsl; rewrite big_split /= hmd in hsu.
  have e1 := hE1 _ (hm_ i) (hr_ i).
  have e2 := hE2 _ (hm_ i) (hr_ i).
  have e3 := hE1 _ hm hr.
  have e4 := hE2 _ hm hr.
  have hs1 : h * s <= h * (s + 1) by rewrite ler_pM2l //; lra.
  split; lra.
apply: real_cvg_eventual_bounds=> c hc.
- have hpos : 0 < radon_value mu f - c by lra.
  by apply: filterS (key _ hpos)=> i [h1 _]; lra.
- have hpos : 0 < c - radon_value mu f by lra.
  by apply: filterS (key _ hpos)=> i [_ h2]; lra.
Qed.

(** Source for [allard_2_6_2_c]: Allard 2.6(2)(c), p. 425:
    lim_(i -> oo) mu_i = mu if and only if liminf_(i -> oo) mu_i(G) >= mu(G)
    for every open G of X and limsup_(i -> oo) mu_i(K) <= mu(K) for every
    compact K of X.  The reverse implication follows the proof route of
    allard_weak_cvg_nonnegative. *)
Theorem allard_2_6_2_c (mu_ : nat -> set X -> \bar R) (mu : set X -> \bar R) :
  (forall i, is_allard_radon_measure (mu_ i)) -> is_allard_radon_measure mu ->
  ((mu_ : nat -> allard_weak_space R X) @ \oo --> (mu : allard_weak_space R X) <->
    (forall G, open G -> (mu G <= limn_einf (fun i => mu_ i G))%E) /\
    (forall C, compact C -> (limn_esup (fun i => mu_ i C) <= mu C)%E)).
Proof.
move=> hmu_ hmu.
have [hm hr] := hFed hmu.
have hm_ i : is_measure (mu_ i) := (hFed (hmu_ i)).1.
have hr_ i : is_radon_measure (mu_ i) := (hFed (hmu_ i)).2.
have hL := @compactly_supported_continuous_functions_lattice R X.
split.
- move=> hcv; have hb := (allard_2_6_2_b mu_ mu).1 hcv.
  split.
  + move=> G hG; apply: limn_einf_ge=> c hc.
    have hsup := allard_radon_open_supremum hDc hDd hlc hmu hG.
    have [_ [u [hut ->]] hcu] : exists2 y,
        [set c | exists f, is_compact_open_test_function G f /\ c = (radon_value mu f)%:E] y &
        (c%:E < y)%E.
      apply: contrapT=> hn.
      have : (mu G <= c%:E)%E.
        apply: (extended_real_supremum_least hsup)=> y hy.
        by rewrite leNgt; apply/negP=> hy'; apply: hn; exists y.
      by rewrite leNgt hc.
    have [huK [hu01 huG]] := hut.
    rewrite lte_fin in hcu.
    have hev : \forall i \near \oo, c < radon_value (mu_ i) u  :=
      real_cvg_eventually_gt (hb u huK) hcu.
    apply: filterS hev=> i hi.
    have hu1 x : u x <= 1 by have /andP [] := hu01 x.
    have hoff x : ~ G x -> u x <= 0.
      move=> hx; have hz : u x = 0.
        by apply: real_function_zero_off_support=> hsx; apply: hx; exact: huG x hsx.
      by rewrite hz.
    have hle := radon_value_le_measure (hm_ i) (hr_ i) huK
      (radon_open_measurable (hr_ i) hG) ler01 hu1 hoff.
    rewrite mul1e in hle; apply: le_trans hle; rewrite lee_fin; exact: ltW.
  + move=> C hC; apply: limn_esup_le=> c hc.
    have [V [hVo [hCV hVc]]] : exists V, open V /\ C `<=` V /\ (mu V < c%:E)%E.
      apply: contrapT=> hn.
      have : (c%:E <= mu C)%E.
        apply: (radon_outer_greatest hr)=> V hV hCV.
        by rewrite leNgt; apply/negP=> hVc; apply: hn; exists V.
      by rewrite leNgt hc.
    pose u := @localized_compact_cutoff R X C V hh hlc hC hVo hCV.
    have hu := @localized_compact_cutoff_specification R X C V hh hlc hC hVo hCV.
    have hcut := localized_compact_cutoff_laws hu.
    have huK : K u := compact_cutoff_function hcut.
    have hu1 x : u x <= 1 by have /andP [] := compact_cutoff_range hcut x.
    have hu0 x : 0 <= u x by have /andP [] := compact_cutoff_range hcut x.
    have hoff x : ~ V x -> u x <= 0.
      move=> hx; have hz : u x = 0.
        apply: real_function_zero_off_support=> hsx; apply: hx.
        exact: localized_compact_cutoff_support hu x hsx.
      by rewrite hz.
    have hle := radon_value_le_measure hm hr huK (radon_open_measurable hr hVo) ler01 hu1 hoff.
    rewrite mul1e in hle.
    have hlt : radon_value mu u < c by rewrite -lte_fin; exact: le_lt_trans hle hVc.
    have hev : \forall i \near \oo, radon_value (mu_ i) u < c  :=
      real_cvg_eventually_lt (hb u huK) hlt.
    apply: filterS hev=> i hi.
    have hon x : C x -> 1 <= u x.
      move=> hx; rewrite /u (compact_cutoff_on_set hcut hx); exact: lexx.
    have hge := radon_value_ge_measure (hm_ i) (hr_ i) huK
      (radon_compact_measurable (hm_ i) (hr_ i) hC) ler01 hon hu0.
    rewrite mul1e in hge; apply: le_trans hge _; rewrite lee_fin; exact: ltW.
- move=> [hopen hcomp]; apply/(allard_2_6_2_b mu_ mu)=> f hf.
  pose fn := fun x => Order.min (f x) 0.
  have hfn : K fn := @function_lattice_truncation R X K hL 0 f (lexx 0) hf.
  pose fp := fun x => f x - fn x.
  have hfp : K fp.
    apply: (@function_lattice_ordered_difference R X K hL fn f hfn hf)=> x.
    by rewrite ge_min lexx.
  have hfp0 x : 0 <= fp x.
    by rewrite /fp /fn subr_ge0 ge_min lexx.
  pose fm := fun x => -1 * fn x.
  have hfm : K fm := compactly_supported_real_scale (-1) hfn.
  have hfm0 x : 0 <= fm x.
    by rewrite /fm /fn mulN1r oppr_ge0 ge_min lexx orbT.
  have hdec nu : is_measure nu -> is_radon_measure nu ->
      radon_value nu f = radon_value nu fp - radon_value nu fm.
    move=> hn hs.
    have e1 : f = (fun x => fp x + fn x) by apply: funext=> x; rewrite /fp subrK.
    rewrite {1}e1 (radon_value_add hn hs hfp hfn) /fm (radon_value_scale (-1) hn hs hfn).
    lra.
  have -> : (fun i => radon_value (mu_ i) f) =
      (fun i => radon_value (mu_ i) fp - radon_value (mu_ i) fm).
    by apply: funext=> i; exact: hdec (hm_ i) (hr_ i).
  rewrite (hdec mu hm hr).
  have h1 := allard_weak_cvg_nonnegative hmu_ hmu hopen hcomp hfp hfp0.
  have h2 := allard_weak_cvg_nonnegative hmu_ hmu hopen hcomp hfm hfm0.
  apply: real_cvg_eventual_bounds=> c hc.
  + have hp : radon_value mu fp - (radon_value mu fp - radon_value mu fm - c) / 2 <
        radon_value mu fp by lra.
    have hq : radon_value mu fm <
        radon_value mu fm + (radon_value mu fp - radon_value mu fm - c) / 2 by lra.
    apply: filterS (filterI (real_cvg_eventually_gt h1 hp) (real_cvg_eventually_lt h2 hq)).
    by move=> i [hi1 hi2]; lra.
  + have hp : radon_value mu fp <
        radon_value mu fp + (c - radon_value mu fp + radon_value mu fm) / 2 by lra.
    have hq : radon_value mu fm - (c - radon_value mu fp + radon_value mu fm) / 2 <
        radon_value mu fm by lra.
    apply: filterS (filterI (real_cvg_eventually_lt h1 hp) (real_cvg_eventually_gt h2 hq)).
    by move=> i [hi1 hi2]; lra.
Qed.

(** Source for [allard_2_6_2_d]: Allard 2.6(2)(d), p. 425: if
    lim_(i -> oo) mu_i = mu, A is a subset of X, Clos A is compact and
    mu(Bdry A) = 0, then lim_(i -> oo) mu_i(A) = mu(A); here
    Bdry A = Clos A ~ Int A. *)
Theorem allard_2_6_2_d (mu_ : nat -> set X -> \bar R) (mu : set X -> \bar R) (A : set X) :
  (forall i, is_allard_radon_measure (mu_ i)) -> is_allard_radon_measure mu ->
  (mu_ : nat -> allard_weak_space R X) @ \oo --> (mu : allard_weak_space R X) ->
  compact (closure A) -> mu (closure A `\` A°) = 0%E ->
  (fun i => mu_ i A) @ \oo --> mu A.
Proof.
move=> hmu_ hmu hcv hAc hA0.
have [hm hr] := hFed hmu.
have hm_ i : is_measure (mu_ i) := (hFed (hmu_ i)).1.
have [hopen hcomp] := (allard_2_6_2_c hmu_ hmu).1 hcv.
have hIA : A° `<=` A := @interior_subset _ A.
have hAC : A `<=` closure A := @subset_closure _ A.
have hCI : (mu (closure A) <= mu A°)%E.
  have hcov : closure A `<=` A° `|` (closure A `\` A°).
    by move=> x hx; case: (pselect (A° x))=> hxi; [left | right].
  have := measure_binary_cover hm hcov.
  by rewrite hA0 adde0.
have hIAe : mu A° = mu A.
  apply/eqP; rewrite eq_le (measure_mono hm hIA) /=.
  exact: le_trans (measure_mono hm hAC) hCI.
have hCAe : mu (closure A) = mu A.
  apply/eqP; rewrite eq_le (measure_mono hm hAC) andbT.
  by rewrite -hIAe.
have hfin : (mu A < +oo)%E by have := radon_compact_finite hr hAc; rewrite hCAe.
have hAa : mu A = (fine (mu A))%:E.
  by rewrite fineK // ge0_fin_numE // (measure_nonnegative hm).
rewrite hAa; apply: ereal_cvg_eventual_bounds.
- move=> c hc.
  have h1 : (c%:E < mu A°)%E by rewrite hIAe hAa lte_fin.
  apply: filterS (limn_einf_gt (lt_le_trans h1 (hopen _ (@open_interior _ A))))=> i hi.
  exact: lt_le_trans hi (measure_mono (hm_ i) hIA).
- move=> c hc.
  have h1 : (mu (closure A) < c%:E)%E by rewrite hCAe hAa lte_fin.
  apply: filterS (limn_esup_lt (le_lt_trans (hcomp _ hAc) h1))=> i hi.
  exact: le_lt_trans (measure_mono (hm_ i) hAC) hi.
Qed.

End WeakConvergence.
