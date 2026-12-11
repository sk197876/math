(** Federer (1969), 5.2.3, p. 534: the approximating
    kernels for the converse of the Legendre necessity.
    A product of normalised powers of (1+cos)/2 in the
    coordinates is a finite cosine sum with nonnegative
    weights. The kernel is at most q^N away from the origin
    on the half-period box and at least r^N near it. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets ring lra.
From Federer Require Import Hom Bilinear BilinearNegation
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  CoordinateProjection InnerProductUP RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed CircularScalarLipschitz
  CircularCosineArcOrder EllipticLegendreTrigonometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CosineSums.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation p := (@CircularTrigonometry.half_period R).
Local Notation ht := (@CircularTrigonometry.laws R).
Local Notation hb := (circular_trig_basic ht).

(** Source for [legendre_cosine_sum]: the finite cosine sum
    t |-> sum_j beta_j cos(t . w_j) used for the kernels
    in the Fourier argument behind 5.2.3, p. 534. *)
Definition legendre_cosine_sum (s : seq (R * X)) (t : X) : R :=
  \sum_(q <- s) q.1 * C (B t q.2).

(** Source for [legendre_cosine_weights]: nonnegative
    weights of a cosine sum, Federer 5.2.3, p. 534. *)
Definition legendre_cosine_weights (s : seq (R * X)) : bool :=
  all (fun q => 0 <= q.1) s.

(** Source for [legendre_cosine_mul]: the weights and
    frequencies of the product of two cosine sums,
    Federer 5.2.3, p. 534. *)
Definition legendre_cosine_mul (s s' : seq (R * X)) : seq (R * X) :=
  flatten [seq [:: (q.1 * q'.1 / 2, q.2 + q'.2); (q.1 * q'.1 / 2, q.2 - q'.2)]
    | q <- s, q' <- s'].

(** Source for [legendre_cosine_one]: the constant one
    as a cosine sum, Federer 5.2.3, p. 534. *)
Definition legendre_cosine_one : seq (R * X) := [:: (1, 0)].

Lemma legendre_cosine_oneE t : legendre_cosine_sum legendre_cosine_one t = 1.
Proof.
rewrite /legendre_cosine_sum big_seq1 /= (bil0r (inner_bilinear hX)).
by rewrite (real_cosine_zero hb) mulr1.
Qed.

Lemma legendre_cosine_one_weights :
  legendre_cosine_weights legendre_cosine_one.
Proof. by rewrite /legendre_cosine_weights /= ler01. Qed.

(** Source for [legendre_cosine_mulE]: the product formula
    for cosine sums, from cos a cos b = (cos(a+b)+cos(a-b))/2,
    Federer 5.2.3, p. 534. *)
Lemma legendre_cosine_mulE s s' t :
  legendre_cosine_sum (legendre_cosine_mul s s') t =
  legendre_cosine_sum s t * legendre_cosine_sum s' t.
Proof.
rewrite /legendre_cosine_sum /legendre_cosine_mul big_flatten /=.
rewrite big_allpairs_dep /= mulr_suml; apply: eq_bigr=> q _.
rewrite mulr_sumr; apply: eq_bigr=> q' _.
rewrite !big_cons big_nil /= addr0.
rewrite (bilDr (inner_bilinear hX)) /GRing.Additive.sort /=.
rewrite (bilDr (inner_bilinear hX)) (bilNr (inner_bilinear hX)).
have hP := circular_cosine_product (B t q.2) (B t q'.2).
change (q.1 * q'.1 / 2 * C (B t q.2 + B t q'.2) +
  q.1 * q'.1 / 2 * C (B t q.2 + - B t q'.2) =
  q.1 * C (B t q.2) * (q'.1 * C (B t q'.2))).
rewrite mulrACA hP; by field.
Qed.

Lemma legendre_cosine_mul_weights s s' :
  legendre_cosine_weights s -> legendre_cosine_weights s' ->
  legendre_cosine_weights (legendre_cosine_mul s s').
Proof.
move=> /allP hs /allP hs'; apply/allP=> q.
rewrite /legendre_cosine_mul => /flattenP [r].
move=> /allpairsPdep [a [b [ha hb' ->]]] hq.
have hab : 0 <= a.1 * b.1 / 2.
  by rewrite divr_ge0 // mulr_ge0 //; [exact: hs|exact: hs'].
by move: hq; rewrite !inE => /orP [] /eqP ->.
Qed.

(** Source for [legendre_cosine_prod]: the cosine sum of
    a finite product of cosine sums, Federer 5.2.3, p. 534. *)
Definition legendre_cosine_prod (I : Type) (r : seq I)
    (F : I -> seq (R * X)) : seq (R * X) :=
  foldr (fun i acc => legendre_cosine_mul (F i) acc) legendre_cosine_one r.

Lemma legendre_cosine_prodE (I : Type) (r : seq I) F t :
  legendre_cosine_sum (@legendre_cosine_prod I r F) t =
  \prod_(i <- r) legendre_cosine_sum (F i) t.
Proof.
elim: r=> [|i r IH]; first by rewrite big_nil legendre_cosine_oneE.
by rewrite big_cons /= legendre_cosine_mulE IH.
Qed.

Lemma legendre_cosine_prod_weights (I : Type) (r : seq I) F :
  (forall i, legendre_cosine_weights (F i)) ->
  legendre_cosine_weights (@legendre_cosine_prod I r F).
Proof.
move=> hF; elim: r=> [|i r IH]; first exact: legendre_cosine_one_weights.
exact: legendre_cosine_mul_weights.
Qed.

(** Source for [legendre_kernel_factor]: the weights and
    frequencies of (1+cos(t_i/L))/2, Federer 5.2.3, p. 534. *)
Definition legendre_kernel_factor (L : R) (i : 'I_m) : seq (R * X) :=
  [:: (1 / 2, 0); (1 / 2, L^-1 *: @coordinate_basis R m i)].

Lemma legendre_kernel_factorE L i t :
  legendre_cosine_sum (legendre_kernel_factor L i) t = (1 + C (t i / L)) / 2.
Proof.
rewrite /legendre_cosine_sum /legendre_kernel_factor !big_cons big_nil /=.
rewrite (bil0r (inner_bilinear hX)) (bilZr (inner_bilinear hX)).
rewrite euclidean_inner_basis (real_cosine_zero hb).
change (1 / 2 * 1 + (1 / 2 * C (L^-1 * t i) + 0) = (1 + C (t i / L)) / 2).
by rewrite [L^-1 * _]mulrC; field.
Qed.

(** Source for [legendre_kernel]: the kernel
    t |-> prod_i ((1+cos(t_i/L))/2)^n, the product of
    normalised powers of (1+cos)/2 in the plan for the
    Fourier argument behind Federer 5.2.3, p. 534. *)
Definition legendre_kernel (L : R) (n : nat) (t : X) : R :=
  \prod_(i < m) ((1 + C (t i / L)) / 2) ^+ n.

(** Source for [legendre_kernel_weights]: the weights and
    frequencies of the kernel, Federer 5.2.3, p. 534. *)
Definition legendre_kernel_weights (L : R) (n : nat) : seq (R * X) :=
  legendre_cosine_prod (index_enum 'I_m)
    (fun i => legendre_cosine_prod (iota 0 n)
      (fun _ => legendre_kernel_factor L i)).

(** Source for [legendre_kernel_cosine_sum]: the kernel is
    a cosine sum with nonnegative weights, Federer 5.2.3,
    p. 534. *)
Theorem legendre_kernel_cosine_sum L n :
  legendre_cosine_weights (legendre_kernel_weights L n) /\
  forall t, legendre_kernel L n t =
    legendre_cosine_sum (legendre_kernel_weights L n) t.
Proof.
split.
  apply: legendre_cosine_prod_weights=> i.
  apply: legendre_cosine_prod_weights=> _.
  have h : (0 : R) <= 1 / 2 by rewrite divr_ge0 ?ler01 ?ler0n.
  by rewrite /legendre_cosine_weights /= h.
move=> t; rewrite /legendre_kernel_weights legendre_cosine_prodE.
apply: eq_bigr=> i _; rewrite legendre_cosine_prodE.
under eq_bigr do rewrite legendre_kernel_factorE.
have -> : iota 0 n = index_iota 0 n by rewrite /index_iota subn0.
by rewrite prodr_const_nat subn0.
Qed.

Lemma legendre_kernel_factor_bounds (x : R) :
  0 <= (1 + C x) / 2 <= 1.
Proof.
have := real_cosine_bound hb x; rewrite ler_norml => /andP [h1 h2].
apply/andP; split; lra.
Qed.

Lemma legendre_kernel_ge0 L n t : 0 <= legendre_kernel L n t.
Proof.
apply: prodr_ge0=> i _; apply: exprn_ge0.
by have /andP [] := legendre_kernel_factor_bounds (t i / L).
Qed.

(** Source for [legendre_cosine_even_abs]: the cosine of
    the absolute value, Federer 5.2.3, p. 534. *)
Lemma legendre_cosine_even_abs x : C `|x| = C x.
Proof.
have [hx|hx] := leP 0 x; first by rewrite ger0_norm.
by rewrite ltr0_norm // (circular_trig_cosine_even ht).
Qed.

(** Source for [legendre_kernel_upper]: away from the
    origin on the half-period box the kernel is at most
    ((1+cos(a/L))/2)^n, Federer 5.2.3, p. 534. *)
Lemma legendre_kernel_upper L n a (t : X) (i : 'I_m) :
  0 < L -> 0 <= a -> a <= `|t i| -> `|t i| <= L * p ->
  legendre_kernel L n t <= ((1 + C (a / L)) / 2) ^+ n.
Proof.
move=> hL ha hai hip.
rewrite /legendre_kernel (bigD1 i) //=.
have hRest : \prod_(j < m | j != i) ((1 + C (t j / L)) / 2) ^+ n <= 1.
  apply: prodr_ile1=> j _; apply/andP; split.
    apply: exprn_ge0.
    by have /andP [] := legendre_kernel_factor_bounds (t j / L).
  apply: exprn_ile1;
    by have /andP [] := legendre_kernel_factor_bounds (t j / L).
have hp := real_trigonometry_pi_positive hb.
have hLi : 0 < L^-1 by rewrite invr_gt0.
have hd : `|t i / L| <= p.
  by rewrite normrM (gtr0_norm hLi) ler_pdivrMr // mulrC.
have hdL : a / L <= `|t i / L|.
  rewrite normrM (gtr0_norm hLi); by rewrite ler_pM2r.
have ha' : 0 <= a / L by rewrite divr_ge0 // ltW.
have hap : a / L <= p := le_trans hdL hd.
have hmp : - p <= a / L by lra.
have hCi : C (t i / L) <= C (a / L).
  rewrite -legendre_cosine_even_abs.
  apply: (@circular_cosine_arc_order R (a / L) `|t i / L| hmp hap
    (normr_ge0 _) hd).2.
  by rewrite ger0_norm.
have hF : 0 <= ((1 + C (t i / L)) / 2) ^+ n.
  by apply: exprn_ge0; have /andP [] := legendre_kernel_factor_bounds (t i / L).
have hFi : ((1 + C (t i / L)) / 2) ^+ n <= ((1 + C (a / L)) / 2) ^+ n.
  apply: lerXn2r; rewrite ?nnegrE.
  - by have /andP [] := legendre_kernel_factor_bounds (t i / L).
  - by have /andP [] := legendre_kernel_factor_bounds (a / L).
  - lra.
have hR0 : 0 <= \prod_(j < m | j != i) ((1 + C (t j / L)) / 2) ^+ n.
  apply: prodr_ge0=> j _; apply: exprn_ge0.
  by have /andP [] := legendre_kernel_factor_bounds (t j / L).
apply: le_trans (ler_wpM2l hF hRest) _; rewrite mulr1; exact: hFi.
Qed.

(** Source for [legendre_kernel_lower]: near the origin the
    kernel is at least (((1+cos(e/L))/2)^m)^n, Federer 5.2.3,
    p. 534. *)
Lemma legendre_kernel_lower L n e (t : X) :
  0 < L -> 0 <= e -> e <= L * p -> (forall i, `|t i| <= e) ->
  (((1 + C (e / L)) / 2) ^+ m) ^+ n <= legendre_kernel L n t.
Proof.
move=> hL he hep hti.
have hp := real_trigonometry_pi_positive hb.
have hLi : 0 < L^-1 by rewrite invr_gt0.
have hep' : e / L <= p by rewrite ler_pdivrMr // mulrC.
have he' : 0 <= e / L by rewrite divr_ge0 // ltW.
rewrite -exprM mulnC exprM.
have hc (c : R) : \prod_(i < m) c = c ^+ m by rewrite prodr_const card_ord.
rewrite -hc /legendre_kernel; apply: ler_prod=> i _.
apply/andP; split.
  by apply: exprn_ge0; have /andP [] := legendre_kernel_factor_bounds (e / L).
apply: lerXn2r; rewrite ?nnegrE.
- by have /andP [] := legendre_kernel_factor_bounds (e / L).
- by have /andP [] := legendre_kernel_factor_bounds (t i / L).
have hd : `|t i / L| <= e / L.
  by rewrite normrM (gtr0_norm hLi); by rewrite ler_pM2r.
have hti' := le_trans hd hep'.
have hC : C (e / L) <= C (t i / L).
  move: hti'; rewrite ler_norml => /andP [h1 h2].
  exact: (@circular_cosine_arc_order R (t i / L) (e / L) h1 h2 he' hep').2 hd.
lra.
Qed.

(** Source for [legendre_bernoulli]: Bernoulli's inequality
    for the comparison of the two kernel bounds, Federer
    5.2.3, p. 534. *)
Lemma legendre_bernoulli (v : R) n :
  0 <= v -> v <= 1 -> 1 - n%:R * v <= (1 - v) ^+ n.
Proof.
move=> hv0 hv1; elim: n=> [|n IH]; first by rewrite mul0r subr0 expr0.
have hx : 0 <= (1 - v) ^+ n by apply: exprn_ge0; lra.
rewrite exprS mulrSr.
have h1 : 0 <= (1 - v) * ((1 - v) ^+ n - (1 - n%:R * v)).
  by apply: mulr_ge0; lra.
have h2 : 0 <= n%:R * v * v by rewrite mulr_ge0 // mulr_ge0.
nra.
Qed.

(** Source for [legendre_kernel_gap]: for every a in
    (0,L pi] there is e in (0,a] with
    (1+cos(a/L))/2 < ((1+cos(e/L))/2)^m, so that the kernel
    mass near the origin dominates geometrically, Federer
    5.2.3, p. 534. *)
Lemma legendre_kernel_gap L a :
  0 < L -> 0 < a -> a <= L * p ->
  exists e, [/\ 0 < e, e <= a &
    (1 + C (a / L)) / 2 < ((1 + C (e / L)) / 2) ^+ m].
Proof.
move=> hL ha hap.
have hp := real_trigonometry_pi_positive hb.
have haL : 0 < a / L by rewrite divr_gt0.
have haLp : a / L <= p by rewrite ler_pdivrMr // mulrC.
have hq1 : C (a / L) < 1.
  rewrite -(real_cosine_zero hb).
  exact: (circular_trig_cosine_decreases ht) (lexx 0) (ltW hp) (ltW haL)
    haLp haL.
pose q := (1 + C (a / L)) / 2.
have hq0 : 0 <= q by have /andP [] := legendre_kernel_factor_bounds (a / L).
have hqlt : q < 1 by rewrite /q; lra.
pose e := Num.min a (L * (1 - q) / (m.+1)%:R).
have hm1 : 0 < (m.+1)%:R :> R by rewrite ltr0n.
have h1q : 0 < 1 - q by lra.
have he0 : 0 < e.
  rewrite lt_min ha /=; apply: divr_gt0=> //; exact: mulr_gt0.
have hea : e <= a by rewrite ge_min lexx.
have heq : e <= L * (1 - q) / (m.+1)%:R by rewrite ge_min lexx orbT.
exists e; split=> //.
pose v := e / (2 * L).
have hv0 : 0 <= v by rewrite divr_ge0 ?mulr_ge0 // ltW.
have hL0 : L != 0 by rewrite gt_eqF.
have hm10 : (m.+1)%:R != 0 :> R by rewrite gt_eqF.
have hv : v <= (1 - q) / (2 * (m.+1)%:R).
  have -> : (1 - q) / (2 * (m.+1)%:R) =
      (L * (1 - q) / (m.+1)%:R) / (2 * L).
    have hm10' : 1 + m%:R != 0 :> R.
      by rewrite gt_eqF //; have := ler0n R m; lra.
    by field; rewrite hL0 hm10'.
  have h2L : 0 <= (2 * L)^-1 by rewrite invr_ge0 mulr_ge0 // ltW.
  exact: (ler_wpM2r h2L heq).
have hm0 : 0 <= m%:R :> R by rewrite ler0n.
have hm10' : 1 + m%:R != 0 :> R.
  by rewrite gt_eqF //; have := ler0n R m; lra.
have hmv : m%:R * v <= (1 - q) / 2.
  apply: le_trans (ler_wpM2l hm0 hv) _.
  have hfrac : m%:R / (m.+1)%:R <= 1 :> R.
    by rewrite ler_pdivrMr // mul1r ler_nat.
  have -> : m%:R * ((1 - q) / (2 * (m.+1)%:R)) =
      (m%:R / (m.+1)%:R) * ((1 - q) / 2).
    by field; rewrite hm10'.
  have h1q2 : 0 <= (1 - q) / 2 by rewrite divr_ge0 // ltW.
  have := ler_wpM2r h1q2 hfrac; rewrite mul1r; exact.
have hv1 : v <= 1.
  apply: le_trans hv _; rewrite ler_pdivrMr ?mulr_gt0 // mul1r.
  have : 1 <= (m.+1)%:R :> R by rewrite ler1n.
  lra.
have hCe : 1 - e / L <= C (e / L).
  have h := circular_cosine_nonexpanding (e / L) 0.
  have heL : 0 <= e / L by rewrite divr_ge0 // ltW.
  rewrite (real_cosine_zero hb) subr0 (ger0_norm heL) in h.
  move: h; rewrite ler_norml => /andP [h3 h4]; lra.
have hFactor : 1 - v <= (1 + C (e / L)) / 2.
  have -> : v = (e / L) / 2 by rewrite /v; field; lra.
  lra.
have hB := legendre_bernoulli m hv0 hv1.
have hpow : (1 - v) ^+ m <= ((1 + C (e / L)) / 2) ^+ m.
  apply: lerXn2r; rewrite ?nnegrE //; lra.
rewrite /q in hmv hq1 *; lra.
Qed.

(** Source for [legendre_geometric_small]: the powers of a
    ratio in [0,1) become arbitrarily small, used for the
    quotient of the two kernel bounds, Federer 5.2.3,
    p. 534. *)
Lemma legendre_geometric_small (r eps : R) :
  0 <= r -> r < 1 -> 0 < eps -> exists n, r ^+ n < eps.
Proof.
move=> hr0 hr1 he.
have [->|hr] := eqVneq r 0; first by exists 1%N; rewrite expr1.
have hrp : 0 < r by rewrite lt_def hr hr0.
pose h := r^-1 - 1.
have hh : 0 < h.
  rewrite /h subr_gt0 -[1]invr1 ltf_pV2 ?posrE //; exact: ltr01.
have hBern n : 1 + n%:R * h <= (1 + h) ^+ n.
  elim: n=> [|n IH]; first by rewrite mul0r addr0 expr0.
  rewrite exprS mulrSr.
  have hx : 0 <= (1 + h) ^+ n by apply: exprn_ge0; lra.
  have : 0 <= h * ((1 + h) ^+ n - (1 + n%:R * h)) by apply: mulr_ge0; lra.
  have : 0 <= n%:R * h * h by rewrite mulr_ge0 ?mulr_ge0 ?ler0n // ltW.
  nra.
pose n := Num.bound (eps^-1 / h).
have hn : eps^-1 / h < n%:R.
  by apply: archi_boundP; rewrite divr_ge0 // ltW // invr_gt0.
exists n.
have h1h : 1 + h = r^-1 by rewrite /h addrC subrK.
have hpos : 0 < (1 + h) ^+ n by apply: exprn_gt0; lra.
have hrn : r ^+ n = ((1 + h) ^+ n)^-1 by rewrite h1h exprVn invrK.
rewrite hrn -[eps]invrK ltf_pV2 ?posrE ?invr_gt0 //.
apply: lt_le_trans (hBern n).
move: hn; rewrite ltr_pdivrMr // => hn; lra.
Qed.
End CosineSums.
