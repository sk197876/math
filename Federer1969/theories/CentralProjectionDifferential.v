(** Federer (1969), 4.2.4, printed p. 401: the differential of the
    projection with centre V. Where alpha(x-c) <> 0 the map
    f(z) = c + beta(z-c)/alpha(z-c), for linear alpha : R^n -> R and
    beta : R^n -> R^n, is differentiable in the sense of 3.1.1, and
    Df(x)(h) = beta(h)/alpha(x-c) - alpha(h) beta(x-c)/alpha(x-c)^2.
    Federer states the differential in the coordinate case; this file
    proves the general formula, and CentralProjectionCoordinate.v
    specialises it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology num_normedtype pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  InnerNorm InnerNormInequalities InnerNormedTopology HilbertFormCompactness
  RealNormUP NormDifferentialUP NormFiniteLinearBound Hom FiniteCoordinates
  CoordinateProjection ProjectionNullImageCore.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.

Section CentralDifferential.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation En := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).

(** Source for [central_projection_map]: f(z) = c + [alpha(z-c)]^{-1}
    beta(z-c), Federer 4.2.4, p. 401. *)
Definition central_projection_map (c : X) (alpha : {linear X -> R^o})
    (beta : {linear X -> X}) (z : X) : X :=
  c + (alpha (z - c))^-1 *: beta (z - c).

Lemma central_functional_bound (alpha : {linear X -> R^o}) :
  exists C, 0 <= C /\ forall h, `|alpha h| <= C * N h.
Proof.
pose a := [ffun i => alpha (@coordinate_basis R n i)].
exists (N a); split; first exact: inner_norm_nonnegative.
move=> h; rewrite (core_functional_vector alpha h).
exact: (inner_cauchy (@euclidean_inner_productP R n)).
Qed.

Lemma central_linear_bound (beta : {linear X -> X}) :
  exists C, 0 <= C /\ forall h, N (beta h) <= C * N h.
Proof.
exact: (@norm_finite_linear_bounded R X X N N
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  n (@coordinate_basis R n) (@coordinate_basisP R n) (hom_of_linear beta)).
Qed.

Lemma central_vector_identity (V : lmodType R) (c B Bh : V) (s t k : R) :
  (c + s *: (B + Bh)) - (c + t *: B) - (t *: Bh - k *: B) =
  (s - t) *: Bh + (s - t + k) *: B.
Proof.
rewrite opprD addrACA subrr add0r scalerDr !scalerDl !scaleNr opprB.
rewrite [s *: B + _]addrC -[_ + s *: B - _]addrA [k *: B + _]addrC.
by rewrite addrACA.
Qed.

Lemma central_increment_identity (c x h : X) (alpha : {linear X -> R^o})
    (beta : {linear X -> X}) :
  let a := alpha (x - c) in let a' := alpha (x + h - c) in
  central_projection_map c alpha beta (x + h) -
    central_projection_map c alpha beta x -
    (a^-1 *: beta h - (alpha h / a ^+ 2) *: beta (x - c)) =
  (a'^-1 - a^-1) *: beta h + (a'^-1 - a^-1 + alpha h / a ^+ 2) *: beta (x - c).
Proof.
move=> a a'; rewrite /central_projection_map /a' /a.
have -> : x + h - c = (x - c) + h by rewrite addrAC.
rewrite (linearD beta).
exact: central_vector_identity.
Qed.

Lemma central_scalar_first (a b : R) :
  a != 0 -> a + b != 0 -> (a + b)^-1 - a^-1 = - b / (a * (a + b)).
Proof. move=> ha hab; field; by rewrite ha hab. Qed.

Lemma central_scalar_second (a b : R) :
  a != 0 -> a + b != 0 ->
  (a + b)^-1 - a^-1 + b / a ^+ 2 = b * b / (a ^+ 2 * (a + b)).
Proof. move=> ha hab; field; by rewrite ha hab. Qed.

Lemma central_remainder_algebra (A Ca Cb u w : R) : A != 0 ->
  Ca * u * (A * (A / 2))^-1 * (Cb * u) +
    Ca * u * (Ca * u) * (A * A * (A / 2))^-1 * w =
  u * (u * (2 * Ca * (A * Cb + Ca * w) / A ^+ 3)).
Proof. move=> hA; field; by rewrite hA. Qed.

(** Source for [central_projection_differential]: Federer 4.2.4, p. 401,
    "D f(x) maps h ..."; for general alpha, beta the differential at x
    with alpha(x-c) <> 0 is
    h |-> beta(h)/alpha(x-c) - alpha(h) beta(x-c)/alpha(x-c)^2. *)
Theorem central_projection_differential (c x : X) (alpha : {linear X -> R^o})
    (beta : {linear X -> X}) (L : Hom X X) :
  alpha (x - c) != 0 ->
  (forall h, L h = (alpha (x - c))^-1 *: beta h -
    (alpha h / alpha (x - c) ^+ 2) *: beta (x - c)) ->
  has_norm_differential N N (fun z => alpha (z - c) != 0)
    (central_projection_map c alpha beta) x L.
Proof.
move=> ha hL.
set a := alpha (x - c).
set v := beta (x - c).
have ha0 : a != 0 by [].
have [Ca [hCa0 hCa]] := central_functional_bound alpha.
have [Cb [hCb0 hCb]] := central_linear_bound beta.
have hapos : 0 < `|a| by rewrite normr_gt0.
pose r := `|a| / (2 * (Ca + 1)).
have hr : 0 < r by rewrite divr_gt0 // mulr_gt0 // ltr_wpDl.
have hNh h : 0 <= N h by exact: inner_norm_nonnegative.
have hlow h : N h < r -> `|a| / 2 <= `|alpha (x + h - c)|.
  move=> hh.
  have -> : x + h - c = (x - c) + h by rewrite addrAC.
  rewrite linearD -/a.
  have h1 : `|alpha h| <= `|a| / 2.
    apply: (le_trans (hCa h)).
    apply: (@le_trans _ _ (Ca * r)); first by rewrite ler_wpM2l // ltW.
    rewrite /r mulrA ler_pdivrMr ?mulr_gt0 ?ltr_wpDl //.
    rewrite mulrA divfK ?pnatr_eq0 //.
    by rewrite mulrC ler_wpM2l ?normr_ge0 // lerDl.
  have h2 : `|a| <= `|a + alpha h| + `|alpha h|.
    by rewrite -{1}(addrK (alpha h) a) ler_normB.
  have h3 : `|a| = `|a| / 2 + `|a| / 2 by rewrite -splitr.
  move: h2; rewrite {1}h3=> h2.
  by have := le_trans h2 (lerD (lexx _) h1); rewrite lerD2r.
have hne h : N h < r -> alpha (x + h - c) != 0.
  move=> hh; rewrite -normr_gt0; apply: (lt_le_trans _ (hlow h hh)).
  by rewrite divr_gt0.
split.
- by exists r; split=> // h hh; exact: hne.
- exact: (@norm_finite_linear_bounded R X X N N
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    n (@coordinate_basis R n) (@coordinate_basisP R n) L).
move=> e he.
pose K := 2 * Ca * (`|a| * Cb + Ca * N v) / `|a| ^+ 3.
have hK : 0 <= K.
  by rewrite /K !mulr_ge0 // ?invr_ge0 ?exprn_ge0 // addr_ge0 // mulr_ge0.
pose d := Order.min r (e / (K + 1)).
have hd : 0 < d by rewrite lt_min hr divr_gt0 // ltr_wpDl.
exists d; split=> // h _ hh.
have hhr : N h < r by apply: (lt_le_trans hh); rewrite ge_min lexx.
have hhe : N h <= e / (K + 1) by apply: ltW; apply: (lt_le_trans hh);
  rewrite ge_min lexx orbT.
rewrite hL (central_increment_identity c x h alpha beta) /= -/a -/v.
set a' := alpha (x + h - c).
have ha' : a' != 0 := hne h hhr.
have hla' : `|a| / 2 <= `|a'| := hlow h hhr.
have he1 : a' = a + alpha h by rewrite /a' addrAC linearD.
have ha1 : a + alpha h != 0 by rewrite -he1.
have hs1 : a'^-1 - a^-1 = - alpha h / (a * a').
  by rewrite he1 (central_scalar_first ha0 ha1).
have hs2 : a'^-1 - a^-1 + alpha h / a ^+ 2 =
    alpha h * alpha h / (a ^+ 2 * a').
  by rewrite he1 (central_scalar_second ha0 ha1).
rewrite hs2 hs1.
have hNt : N ((- alpha h / (a * a')) *: beta h +
    (alpha h * alpha h / (a ^+ 2 * a')) *: v) <=
    `|alpha h / (a * a')| * N (beta h) +
    `|alpha h * alpha h / (a ^+ 2 * a')| * N v.
  apply: (le_trans (inner_norm_triangle (@euclidean_inner_productP R n) _ _)).
  by rewrite !(inner_normZ (@euclidean_inner_productP R n)) mulNr normrN.
apply: (le_trans hNt).
set A := `|a| in hapos hla' hK *.
set u := N h in hhr hhe hh *.
have hu : 0 <= u := hNh h.
have hp : `|alpha h| <= Ca * u := hCa h.
have hp0 : 0 <= `|alpha h| := normr_ge0 _.
have hA2 : 0 < A / 2 by rewrite divr_gt0.
have hq0 : 0 < `|a'| := lt_le_trans hA2 hla'.
have hA0 : A != 0 by rewrite gt_eqF.
have hinv1 : (A * `|a'|)^-1 <= (A * (A / 2))^-1.
  by rewrite lef_pV2 ?posrE ?mulr_gt0 ?invr_gt0 ?ltr0n // ler_pM2l.
have hinv2 : (A * A * `|a'|)^-1 <= (A * A * (A / 2))^-1.
  by rewrite lef_pV2 ?posrE ?mulr_gt0 ?invr_gt0 ?ltr0n // ler_pM2l ?mulr_gt0.
rewrite !normf_div !normrM -/A.
have ht1 : `|alpha h| / (A * `|a'|) * N (beta h) <=
    Ca * u * (A * (A / 2))^-1 * (Cb * u).
  apply: ler_pM; [|exact: hNh| |exact: hCb].
    by rewrite mulr_ge0 // invr_ge0 mulr_ge0 // ltW.
  by apply: ler_pM=> //; rewrite invr_ge0 mulr_ge0 // ltW.
have ht2 : `|alpha h| * `|alpha h| / (A * A * `|a'|) * N v <=
    Ca * u * (Ca * u) * (A * A * (A / 2))^-1 * N v.
  apply: ler_pM; [| exact: hNh | | exact: lexx].
    by rewrite !mulr_ge0 // invr_ge0 !mulr_ge0 // ltW.
  apply: ler_pM=> //; first by rewrite mulr_ge0.
    by rewrite invr_ge0 !mulr_ge0 // ltW.
  exact: ler_pM.
apply: (le_trans (lerD ht1 ht2)).
rewrite /K -/A central_remainder_algebra //.
rewrite [e * u]mulrC; apply: ler_wpM2l=> //.
apply: (@le_trans _ _ (e / (K + 1) * K)); first exact: ler_wpM2r.
rewrite mulrAC ler_pdivrMr ?ltr_wpDl //.
by apply: ler_wpM2l; [exact: ltW | rewrite lerDl].
Qed.
End CentralDifferential.
