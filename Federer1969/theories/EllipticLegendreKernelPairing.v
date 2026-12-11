(** Federer (1969), 5.2.3, p. 534: the kernel fields in
    the Fourier argument for the converse of the Legendre
    necessity. For a cosine sum k with nonnegative weights,
    the field G(x) = sum_j beta_j (cos(x.w_j) Z_j - sin(x.w_j) W_j)
    built from the rank-one moments of a test gradient is the
    convolution of k with the gradient, and the integral of
    a form d(D theta, G) is a nonnegative combination of the
    values of d on rank-one maps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear BilinearNegation GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct CoordinateProjection
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed EllipticSystemForms EllipticLegendreTrigonometry
  EllipticLegendreCosineSums EllipticLegendreFourierPairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [legendre_left_hom]: the linear functional
    u |-> b(u,z) of a bilinear form, Federer 1.1.1, p. 8,
    used in 5.2.3, p. 534. *)
Definition legendre_left_hom (R : realType) (V : lmodType R)
    (b : V -> V -> R^o) (hb : @TensorUP.bilinear R V V R^o b) (z : V) :
  Hom V R^o :=
  @HomMap R V R^o (fun u => b u z) (introT (asboolP _) (hb.1 z)).

Lemma legendre_bilinear_sumr (R : realType) (V : lmodType R)
    (b : V -> V -> R^o) (hb : @TensorUP.bilinear R V V R^o b)
    (I : Type) (r : seq I)
    (u : V) (F : I -> V) :
  b u (\sum_(i <- r) F i) = \sum_(i <- r) b u (F i).
Proof.
elim: r=> [|i r IH]; first by rewrite !big_nil (bil0r hb).
by rewrite !big_cons (bilDr hb) IH.
Qed.

Lemma legendre_bilinear_suml (R : realType) (V : lmodType R)
    (b : V -> V -> R^o) (hb : @TensorUP.bilinear R V V R^o b)
    (I : Type) (r : seq I)
    (u : V) (F : I -> V) :
  b (\sum_(i <- r) F i) u = \sum_(i <- r) b (F i) u.
Proof.
elim: r=> [|i r IH]; first by rewrite !big_nil (bil0l hb).
by rewrite !big_cons (bilDl hb) IH.
Qed.

Section KernelPairing.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Variable theta : X -> Y.
Local Notation D := (@current_map_differential R m k setT theta).
Variables sg ta : X -> Y.
Hypothesis hMom : forall w : X,
  legendre_hom_integral (fun x => C (B x w) *: D x) (r1 w (sg w)) /\
  legendre_hom_integral (fun x => S (B x w) *: D x) (- r1 w (ta w)).

(** Source for [legendre_kernel_field]: the field
    x |-> sum_j beta_j (cos(x.w_j) Z_j - sin(x.w_j) W_j) with the
    rank-one moments Z_j, W_j of the gradient, Federer 5.2.3,
    p. 534. *)
Definition legendre_kernel_field (s : seq (R * X)) (x : X) : H :=
  \sum_(q <- s) q.1 *: (C (B x q.2) *: r1 q.2 (sg q.2) -
    S (B x q.2) *: r1 q.2 (ta q.2)).

Lemma legendre_moment_pairing (b : H -> H -> R^o)
    (hb : @TensorUP.bilinear R H H R^o b) (w : X) (Z1 Z2 : H) :
  is_measure_integral mu (real_total_integrand
    (fun x : T => C (B x w) * b (D x) Z1)) (b (r1 w (sg w)) Z1)%:E /\
  is_measure_integral mu (real_total_integrand
    (fun x : T => S (B x w) * b (D x) Z2)) (- b (r1 w (ta w)) Z2)%:E.
Proof.
have [h1 h2] := hMom w.
have i1 := legendre_hom_integral_linear
  (hom_as_linear (legendre_left_hom hb Z1)) h1.
have i2 := legendre_hom_integral_linear
  (hom_as_linear (legendre_left_hom hb Z2)) h2.
split.
- have -> : (fun x : T => C (B x w) * b (D x) Z1) =
      (fun x : T => hom_as_linear (legendre_left_hom hb Z1) (C (B x w) *: D x)).
    by apply: funext=> x; rewrite hom_as_linearE /= (bilZl hb).
  exact: i1.
- have -> : (fun x : T => S (B x w) * b (D x) Z2) =
      (fun x : T => hom_as_linear (legendre_left_hom hb Z2) (S (B x w) *: D x)).
    by apply: funext=> x; rewrite hom_as_linearE /= (bilZl hb).
  have -> : - b (r1 w (ta w)) Z2 =
      hom_as_linear (legendre_left_hom hb Z2) (- r1 w (ta w)).
    by rewrite hom_as_linearE /= (bilNl hb).
  exact: i2.
Qed.

(** Source for [legendre_kernel_field_energy]: the integral
    of d(D theta, G) is the sum of the weighted values of d
    on the rank-one moments, Federer 5.2.3, p. 534. *)
Lemma legendre_kernel_field_energy (d : H -> H -> R^o)
    (hd : @TensorUP.bilinear R H H R^o d) (s : seq (R * X)) :
  is_measure_integral mu (real_total_integrand
    (fun x : T => d (D x) (legendre_kernel_field s x)))
    (\sum_(q <- s) q.1 * (d (r1 q.2 (sg q.2)) (r1 q.2 (sg q.2)) +
      d (r1 q.2 (ta q.2)) (r1 q.2 (ta q.2))))%:E.
Proof.
pose hm := euclidean_lebesgue_is_measure R m.
have -> : (fun x : T => d (D x) (legendre_kernel_field s x)) =
    (fun x : T => \sum_(q <- s) q.1 * (C (B x q.2) * d (D x) (r1 q.2 (sg q.2)) -
      S (B x q.2) * d (D x) (r1 q.2 (ta q.2)))).
  apply: funext=> x; rewrite /legendre_kernel_field legendre_bilinear_sumr //.
  apply: eq_bigr=> q _.
  by rewrite (bilZr hd) (bilDr hd) (bilNr hd) !(bilZr hd).
apply: legendre_integral_sum=> q.
have [h1 h2] :=
  legendre_moment_pairing hd q.2 (r1 q.2 (sg q.2)) (r1 q.2 (ta q.2)).
have h := real_total_integral_subtract hm h1 h2.
rewrite opprK in h.
exact: (real_total_integral_scale hm q.1 h).
Qed.

(** Source for [legendre_kernel_field_energy_nonneg]: for
    nonnegative weights and a form nonnegative on rank-one
    maps, the integral of d(D theta, G) is nonnegative,
    Federer 5.2.3, p. 534. *)
Lemma legendre_kernel_field_energy_nonneg (d : H -> H -> R^o)
    (s : seq (R * X)) :
  legendre_cosine_weights s ->
  (forall (v : X) (y : Y), 0 <= d (r1 v y) (r1 v y)) ->
  0 <= \sum_(q <- s) q.1 * (d (r1 q.2 (sg q.2)) (r1 q.2 (sg q.2)) +
      d (r1 q.2 (ta q.2)) (r1 q.2 (ta q.2))).
Proof.
move=> /allP hs hr; rewrite big_seq; apply: sumr_ge0=> q hq.
by apply: mulr_ge0; [exact: hs|exact: addr_ge0].
Qed.

(** Source for [legendre_kernel_field_convolution]: the
    field G is the convolution of the cosine sum k with the
    gradient, tested against a fixed linear map P, Federer
    5.2.3, p. 534. *)
Lemma legendre_kernel_field_convolution (s : seq (R * X)) (x : X) (P : H) :
  is_measure_integral mu (real_total_integrand
    (fun y : T => legendre_cosine_sum s (x - y) * Q (D y) P))
    (Q (legendre_kernel_field s x) P)%:E.
Proof.
pose hm := euclidean_lebesgue_is_measure R m.
have hQ := inner_bilinear hH.
have -> : (fun y : T => legendre_cosine_sum s (x - y) * Q (D y) P) =
    (fun y : T => \sum_(q <- s) q.1 * (C (B x q.2) * (C (B y q.2) * Q (D y) P) +
      S (B x q.2) * (S (B y q.2) * Q (D y) P))).
  apply: funext=> y; rewrite /legendre_cosine_sum mulr_suml.
  apply: eq_bigr=> q _.
  rewrite (bilDl (inner_bilinear hX)) (bilNl (inner_bilinear hX)).
  rewrite circular_cosine_difference; ring.
have -> : Q (legendre_kernel_field s x) P =
    \sum_(q <- s) q.1 * (C (B x q.2) * Q (r1 q.2 (sg q.2)) P +
      S (B x q.2) * - Q (r1 q.2 (ta q.2)) P).
  rewrite /legendre_kernel_field legendre_bilinear_suml //.
  apply: eq_bigr=> q _.
  rewrite (bilZl hQ) (bilDl hQ) (bilNl hQ) !(bilZl hQ).
  change (q.1 * (C (B x q.2) * Q (r1 q.2 (sg q.2)) P +
    - (S (B x q.2) * Q (r1 q.2 (ta q.2)) P)) =
    q.1 * (C (B x q.2) * Q (r1 q.2 (sg q.2)) P +
      S (B x q.2) * - Q (r1 q.2 (ta q.2)) P)).
  by rewrite mulrN.
apply: legendre_integral_sum=> q.
have [h1 h2] := legendre_moment_pairing hQ q.2 P P.
have h := real_total_integral_add hm
  (real_total_integral_scale hm (C (B x q.2)) h1)
  (real_total_integral_scale hm (S (B x q.2)) h2).
exact: (real_total_integral_scale hm q.1 h).
Qed.
End KernelPairing.
