(** MK2.tex, thm:ho, proof of (est) for q >= 3, ll. 2961–3051, with
    Federer (1969), 3.1.11, p. 223, and 5.2.15, pp. 554–558: the data
    of the step from order q - 1 to order q.

    - [ho_step_word_seq]: every sequence of length p is the word of a
      map 'I_p -> 'I_m;
    - [ho_size_bound_subset], [ho_size_bound_of_scaled]: size bounds on
      subsets and from scaled norms (MK2 mr:H:cited, l. 2290);
    - [ho_partial_cat]: D_s' (D_s g) = D_(s' s) g (Federer 3.1.11);
    - [ho_step_order_bounds]: size bounds F / t^(size w - 1) of the
      partials D_w g, 1 <= size w <= J, give the order-(J - size s)
      bounds t F / t^(size s) of D_s g (MK2 lem:ho:tower, l. 2700);
    - [ho_derivative_term_ge0], [ho_derivative_term_le_sum]: the summand
      of order p is at most the sum of order n >= p (MK2 l. 2840);
    - [ho_step_partial_size]: the summand of order p = size s at most F
      gives the size bound F / rho^(p - 1) of D_s f (MK2 l. 2985);
    - [ho_step_differential_bounds]: size bounds F of the columns D_i f
      give |Df| <= m F and h_delta(Df) <= m F / t^delta;
    - [ho_step_ellipticity], [ho_step_coefficient_holder]: A(x) lies in
      W(c, M) and h_delta(A) <= alpha_3 h_delta(psi) (MK2 ll. 2754–2797,
      Federer 5.2.15(5), p. 554). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric InnerConvex HilbertFormCompactness ProductInner
  ScalarInnerProduct RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity CurrentMapDifferential SymmetricForms
  ContinuousMultilinearNorm
  SymmetricOperatorNorm ContinuousMultilinearUP ContinuousMultilinearSealed
  CoveringFamilyUP MetricClosedBalls RealPower HolderConstant
  EllipticSystemForms FrozenSystemStatements RegularityStatement
  RegularityJetPartials RegularityOmegaClasses RegularityLinearStep
  RegularitySetup RegularityJetBounds RegularityQ2Bounds HoStatement
  HoLegendre HoScaledNormLaws HoScaledNormProduct HoJetPartials
  HoQualitative HoOrderBound HoOrderLift HoIngredientBounds
  HoTheoremSkeleton RegularityHomColumns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoStepProofGeneric.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).
Local Notation Dp := (regularity_partial hC).

(** Source for [ho_step_word_seq]: Federer 3.1.11, p. 223: a sequence
    of length p in 'I_m is the word of a map 'I_p -> 'I_m. *)
Lemma ho_step_word_seq (p : nat) (s : seq 'I_m) :
  size s = p -> exists t : {ffun 'I_p -> 'I_m}, [seq t l | l <- enum 'I_p] = s.
Proof.
move=> <-; exists [ffun l => tnth (in_tuple s) l].
transitivity [seq tnth (in_tuple s) l | l <- enum 'I_(size s)].
  by apply: eq_map=> l; rewrite ffunE.
exact: map_tnth_enum.
Qed.

(** Source for [ho_size_bound_subset]: MK2 mr:H:cited, l. 2290: a size
    bound on K' is a size bound on every subset K. *)
Lemma ho_size_bound_subset (K K' : set X) (t delta : R) (u : X -> W) (B : R) :
  K `<=` K' -> ho_size_bound hC K' t delta u B ->
  ho_size_bound hC K t delta u B.
Proof.
move=> hK [a [h [ha [hu [[hh0 hh] hB]]]]]; exists a, h; do !split=> //.
- by move=> x hx; apply: hu; exact: hK.
- by move=> x y hx hy; apply: hh; exact: hK.
Qed.

(** Source for [ho_size_bound_of_scaled]: MK2 mr:H:cited, l. 2290: the
    scaled norm on K' at most B, K' nonempty and t > 0, give the size
    bound B on every subset K of K'. *)
Lemma ho_size_bound_of_scaled (K K' : set X) (t delta B : R) (u : X -> W)
    (x0 : X) :
  K `<=` K' -> K' x0 -> 0 < t ->
  (@ho_scaled_norm R T TW NW (u : T -> TW) (K' : set T) t delta <= B%:E)%E ->
  ho_size_bound hC K t delta u B.
Proof.
move=> hK hx0 ht hle; apply: (ho_size_bound_subset hK).
have hge := @ho_scaled_norm_ge_value R T TW NW (u : T -> TW) K' t delta x0 hx0.
set S := ho_scaled_norm _ _ _ _ _ in hle hge.
have [s hs] : exists s : R, S = s%:E.
  move: hle hge; case: S=> [s _ _| |]; first by exists s.
  - by rewrite leye_eq.
  - by rewrite leeNy_eq.
have [a1 [a2 [h1 [h2 [hse [hsup hhol]]]]]] := ho_scaled_norm_parts hx0 ht hs.
exists a1, a2; split=> //; split=> //; split=> //.
by rewrite -hse -lee_fin -hs.
Qed.

(** Source for [ho_partial_cat]: Federer 3.1.11, p. 223: for g of class
    size s' + size s on U, D_s' (D_s g) = D_(s' s) g on U. *)
Lemma ho_partial_cat (U : set X) (g : X -> W) (s s' : seq 'I_m) (x : X) :
  norm_class GX GW U g (size s' + size s) -> U x ->
  Dp U (Dp U g s) s' x = Dp U g (s' ++ s) x.
Proof.
elim: s' x=> [|i s' ih] x hg hx.
  by apply: (@regularity_partial_value R m W C hC U (Dp U g s) [::] x); split.
have hs : norm_class GX GW U (Dp U g s) (size s').+1.
  by apply: regularity_partial_seq_class; rewrite addnC.
rewrite (regularity_partial_cons i hs hx) /=.
rewrite [RHS](regularity_partial_cons i _ hx); last by rewrite size_cat -addSn.
apply: regularity_partial_agree=> //.
- move=> y hy; apply: ih=> //.
  by apply: norm_class_lower hg; rewrite /= addSn.
- by apply: regularity_partial_seq_class; rewrite addn1.
Qed.

(** Source for [ho_step_order_bounds]: MK2 lem:ho:tower, l. 2700, and
    thm:ho, proof, l. 2985, with Federer 3.1.11, p. 223: if g is of
    class J on U and D_w g has the size bound F / t^(size w - 1) on K
    for 1 <= size w <= J, then D_s g has the order-(J - size s) bound
    t F / t^(size s) for 1 <= size s <= J. *)
Lemma ho_step_order_bounds (U K : set X) (t delta F : R) (J : nat)
    (g : X -> W) :
  0 < t -> K `<=` U -> (forall y, U y -> norm_domain_interior NX U y) ->
  norm_class GX GW U g J ->
  (forall w : seq 'I_m, (1 <= size w <= J)%N ->
    ho_size_bound hC K t delta (Dp U g w) (F / t ^+ (size w).-1)) ->
  forall s : seq 'I_m, (1 <= size s <= J)%N ->
    ho_order_bound hC U K t delta (J - size s) (Dp U g s)
      (t * F / t ^+ size s).
Proof.
move=> ht hKU hU hg hw s /andP [hs1 hsJ].
apply: ho_order_bound_of_partials=> //.
  by apply: regularity_partial_seq_class; rewrite subnKC.
move=> s' hs'.
have hsz : (size s' + size s <= J)%N by rewrite -(subnK hsJ) leq_add2r.
have hcat : (1 <= size (s' ++ s) <= J)%N.
  by rewrite size_cat hsz andbT (leq_trans hs1) // leq_addl.
have ht0 : t != 0 by rewrite gt_eqF.
have hb : t * F / t ^+ size s / t ^+ size s' = F / t ^+ (size (s' ++ s)).-1.
  rewrite size_cat; move: hs1; case: (size s)=> [|n] // _.
  rewrite addnS /= exprS exprD.
  have h1 : t ^+ n != 0 by rewrite expf_neq0.
  have h2 : t ^+ size s' != 0 by rewrite expf_neq0.
  by field; rewrite h1 h2 ht0.
rewrite hb; apply: (ho_size_bound_agree _ (hw _ hcat))=> x hx.
by rewrite ho_partial_cat //; [apply: norm_class_lower hg|exact: hKU].
Qed.
End HoStepProofGeneric.

Section HoStepProofData.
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
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation TP := (real_norm_metric_space GP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation ZNY :=
  (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZY :=
  (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation Dy := (regularity_partial hY).
Local Notation sum := (@ho_derivative_sum R m k).

(** Source for [ho_derivative_term_ge0]: MK2 thm:ho (est), l. 2840:
    the summands are nonnegative for 0 <= r. *)
Lemma ho_derivative_term_ge0 (f : X -> Y) (b : T) (rho r delta : R)
    (p : nat) :
  0 <= rho -> 0 <= r -> (0 <= ho_derivative_term f b rho r delta p)%E.
Proof.
move=> hrho hr; rewrite /ho_derivative_term; apply: mule_ge0.
  by rewrite lee_fin exprn_ge0.
have hb : B b r b by rewrite /metric_closed_ball /= mdistxx.
apply: le_trans (ho_scaled_norm_ge_value _ _ _ _ hb); rewrite lee_fin.
exact: real_seminorm_nonnegative
  (continuous_multilinear_norm_is_norm GY (hZY p)).1 _.
Qed.

(** Source for [ho_derivative_term_le_sum]: MK2 thm:ho (est), l. 2840:
    for 1 <= p <= n the summand of order p is at most the sum of
    order n. *)
Lemma ho_derivative_term_le_sum (f : X -> Y) (b : T) (rho r delta : R)
    (p n : nat) :
  0 <= rho -> 0 <= r -> (1 <= p <= n)%N ->
  (ho_derivative_term f b rho r delta p <= sum f b rho r delta n)%E.
Proof.
move=> hrho hr; elim: n=> [|n ih] hp.
  by case/andP: hp=> h1 h0; move: (leq_trans h1 h0).
have hs0 : (0 <= sum f b rho r delta n)%E.
  by apply: sume_ge0=> i _; exact: (ho_derivative_term_ge0 f b delta i hrho hr).
rewrite ho_derivative_sum_recr.
case/andP: hp=> hp1; rewrite leq_eqVlt=> /orP [/eqP ->|hpn].
  exact: leeDr hs0.
apply: le_trans (ih _) _; first by rewrite hp1.
exact: leeDl (ho_derivative_term_ge0 _ _ _ _ hrho hr).
Qed.

(** Source for [ho_step_partial_size]: MK2 thm:ho, proof, l. 2985, with
    mr:H:cited, l. 2290: if the summand of order p = size s >= 1 on
    B(b, r), r < rho, is at most F, then D_s f (on U(b, rho)) has the
    size bound F / rho^(p - 1) on every K in B(b, r). *)
Lemma ho_step_partial_size (f : X -> Y) (b : T) (rho r delta F : R)
    (K : set X) (s : seq 'I_m) :
  0 < rho -> 0 <= r -> r < rho -> K `<=` B b r ->
  norm_class GX GY (Bo b rho) f (size s) ->
  (ho_derivative_term f b rho r delta (size s) <= F%:E)%E ->
  ho_size_bound hY K rho delta (Dy (Bo b rho) f s) (F / rho ^+ (size s).-1).
Proof.
move=> hrho hr hrrho hK hf hF.
have [t ht] := ho_step_word_seq (erefl (size s)).
have hBB : B b r `<=` Bo b rho by move=> x hx; exact: le_lt_trans hx hrrho.
have hb : B b r b by rewrite /metric_closed_ball /= mdistxx.
apply: (ho_size_bound_of_scaled hK hb hrho).
rewrite -ht size_map size_enum_ord.
apply: le_trans (ho_partial_scaled_le_jet rho delta t hf hBB) _.
have hP : 0 < rho ^+ (size s).-1 by rewrite exprn_gt0.
move: hF; rewrite /ho_derivative_term.
set S := ho_scaled_norm _ _ _ _ _; case: S=> [x| |] //.
- by rewrite -EFinM !lee_fin=> h; rewrite ler_pdivlMr // mulrC.
- by rewrite mulry gtr0_sg // mul1e leye_eq.
- by rewrite leNye.
Qed.

(** Source for [ho_step_differential_bounds]: MK2 thm:ho, proof,
    eq:ho:H-vs-E, l. 2858, with Federer 1.7.9, p. 35: if the columns
    D_i f = Df e_i have the size bound F on K, then |Df| <= m F on K
    and h_delta(Df|K) <= m F / t^delta. *)
Lemma ho_step_differential_bounds (U K : set X) (f : X -> Y)
    (t delta F : R) :
  0 < t -> 0 <= F ->
  (forall (i : 'I_m) x, K x -> Dy U f [:: i] x = D U f x (e i)) ->
  (forall i : 'I_m, ho_size_bound hY K t delta (Dy U f [:: i]) F) ->
  (forall x, K x -> NH (D U f x) <= m%:R * F) /\
  is_holder_bound (K : set T) (D U f : T -> TH) delta
    (m%:R * F / real_power t delta).
Proof.
move=> ht hF hcol hsz.
have hP : 0 < real_power t delta := real_power_strictly_positive delta ht.
have hi (i : 'I_m) : (forall x, K x -> NY (D U f x (e i)) <= F) /\
    (forall x y, K x -> K y -> NY (D U f x (e i) - D U f y (e i)) <=
      F / real_power t delta * real_power (NX (x - y)) delta).
  have [a [h [ha [hu [[hh0 hh] hB]]]]] := hsz i.
  split=> [x hx|x y hx hy].
    rewrite -hcol //; apply: le_trans (hu x hx) _; apply: le_trans hB.
    by rewrite lerDl mulr_ge0 // ltW.
  rewrite -!hcol //; have := hh x y hx hy; rewrite !inner_metric_distanceE.
  move=> hxy; apply: le_trans hxy _.
  apply: ler_wpM2r; first exact: real_power_nonnegative.
  by rewrite ler_pdivlMr // mulrC; lra.
split.
  move=> x hx.
  have -> : m%:R * F = \sum_(i < m) F by rewrite sumr_const card_ord mulr_natl.
  apply: le_trans (regularity_hom_norm_columns _) _.
  by apply: ler_sum=> i _; exact: (hi i).1.
split; first by rewrite divr_ge0 ?mulr_ge0 ?ler0n // ltW.
move=> x y hx hy; rewrite !inner_metric_distanceE.
have -> : m%:R * F / real_power t delta * real_power (NX (x - y)) delta =
    \sum_(i < m) (F / real_power t delta * real_power (NX (x - y)) delta).
  by rewrite sumr_const card_ord -mulr_natl; ring.
apply: le_trans (regularity_hom_norm_columns _) _.
by apply: ler_sum=> i _; exact: (hi i).2.
Qed.

(** Source for [ho_step_ellipticity]: MK2 thm:ho, (v) and (vii),
    ll. 2780–2797, with def:ho:W, l. 2174: if A(x) is the form
    D^2 G(w) restricted to H and w in Z, then A(x) satisfies the strong
    Legendre–Hadamard condition with c and |A(x)| <= M. *)
Lemma ho_step_ellipticity (c M : R) (V : set P) (G : P -> R^o)
    (A : X -> S_m H R^o 2) (Z : set P) (x : X) (w : P) :
  0 < c ->
  (forall sigma tau : H, A x [tuple sigma; tau] =
    regularity_second V G ((0, 0), sigma) ((0, 0), tau) w) ->
  Z w ->
  (forall w : P, Z w -> exists Ups : S_m H R^o 2,
    ho_legendre_set c M Ups /\ forall sigma tau : H,
      Ups [tuple sigma; tau] =
        regularity_second V G ((0, 0), sigma) ((0, 0), tau) w) ->
  is_strong_ellipticity_bound (A x) c /\
  (symmetric_operator_norm GH.1 NS (A x) <= M%:E)%E.
Proof.
move=> hc hA hw hW; have [Ups [hUps hUpsE]] := hW w hw.
have -> : A x = Ups by apply: ho_form_ext=> sigma tau; rewrite hUpsE hA.
exact: ho_legendre_set_bound hc hUps.
Qed.

(** Source for [ho_step_coefficient_holder]: MK2 thm:ho, proof,
    l. 2990, with Federer 5.2.15(5), p. 554: if A(x) is D^2 G(psi x)
    restricted to H on S0, psi(S0) lies in a convex Z with
    |D^3 G| <= alpha_3 on Z, and Kp is a Hölder bound of psi on S0,
    then alpha_3 Kp is a Hölder bound of A on S0. *)
Lemma ho_step_coefficient_holder (V Z : set P) (G : P -> R^o) (U : set X)
    (f : X -> Y) (A : X -> S_m H R^o 2) (S0 : set X) (n : nat)
    (delta a3 Kp : R) :
  norm_class GP GS V G n -> (3 <= n)%N -> Z `<=` V -> is_inner_convex Z ->
  0 <= a3 ->
  (forall y, Z y -> ZNG 3%N (regularity_integrand_jet V G 3%N y) <= a3) ->
  (forall x, S0 x -> Z (regularity_lift U f x)) ->
  (forall x, S0 x -> forall sigma tau : H,
    A x [tuple sigma; tau] =
      regularity_second V G ((0, 0), sigma) ((0, 0), tau)
        (regularity_lift U f x)) ->
  is_holder_bound (S0 : set T) (regularity_lift U f : T -> TP) delta Kp ->
  elliptic_coefficient_holder_bound (S0 : set T) A delta (a3 * Kp).
Proof.
move=> hG hn hZV hZ ha3 hb3 hSZ hA [hK0 hK].
split; first exact: mulr_ge0.
move=> x y hx hy.
have hd := hK x y hx hy; rewrite real_norm_metric_distanceE in hd.
have hr0 : 0 <= real_power (mdist x y) delta := real_power_nonnegative _ _.
apply: (regularity_form_distance (e := a3 * Kp * real_power (mdist x y) delta)).
  by rewrite !mulr_ge0.
move=> s t; rewrite !hA //.
apply: le_trans (regularity_second_difference_bound ((0, 0), s) ((0, 0), t)
  hG hn hZV hZ ha3 hb3 (hSZ y hy) (hSZ x hx)) _.
rewrite !(@ho_hom_slot_norm R m k).
have hs := inner_norm_nonnegative hH s.
have ht := inner_norm_nonnegative hH t.
have hyx : NP (regularity_lift U f y - regularity_lift U f x) <=
    Kp * real_power (mdist x y) delta.
  by rewrite -opprB inner_normN.
have hst : 0 <= a3 * NH s * NH t by rewrite !mulr_ge0.
apply: le_trans (ler_wpM2l hst hyx) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End HoStepProofData.
