(** Federer (1969), 5.2.7, pp. 541-542, and 3.1.1, p. 211: if K is of
    class infinity on R^m ~ {0} and essentially homogeneous of degree
    lambda, then the iterated partial derivative D_(i_1) ... D_(i_r) K is
    essentially homogeneous of degree lambda - r; for negative degree it
    is positively homogeneous. If K(-x) = K(x) for x <> 0, then
      D_(i_1) ... D_(i_r) K(-x) = (-1)^r D_(i_1) ... D_(i_r) K(x). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct InnerNorm
  HilbertFormCompactness EuclideanCoordinateMetric NormClassOneUP NormRegularity
  NormRegularityDerivativeField ContinuousMultilinearUP
  ContinuousMultilinearOne ContinuousMultilinearSealed
  NormedCurveDerivativeUP NormPartialDerivative SphereIntegralOpenClass
  EssentialHomogeneityUP EssentialKernelDirectionalDerivative
  EssentialKernelHolderClassMeanZero CoordinatePartials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EssentialCoordinatePartials.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation e := (@coordinate_basis R m).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X V N NV hN hNV).
Local Notation ev :=
  (fun j => @ContinuousMultilinear.evaluation R j X V N NV hN hNV).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X V N NV hN hNV).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X V N NV hN hNV).

(** Source for [essentially_homogeneous_punctured_agreement]: Federer
    5.2.7, p. 541: essential homogeneity concerns the values off 0. *)
Lemma essentially_homogeneous_punctured_agreement (degree : R)
    (K K' : X -> V) :
  (forall x, x != 0 -> K x = K' x) ->
  is_essentially_homogeneous_kernel N degree K ->
  is_essentially_homogeneous_kernel N degree K'.
Proof.
move=> hKK [P [Q [hP [hQ hK]]]]; exists P, Q; split=> //; split=> //.
by move=> x hx; rewrite -hKK // hK.
Qed.

(** Source for [coordinate_partial_essential]: Federer 5.2.7, p. 542:
    D_i K is essentially homogeneous of degree lambda - 1. *)
Lemma coordinate_partial_essential (degree : R) (K : X -> V) (i : 'I_m) :
  norm_class_all_orders hN hNV punctured K ->
  is_essentially_homogeneous_kernel N degree K ->
  is_essentially_homogeneous_kernel N (degree - 1)
    (coordinate_partial_value NV K i).
Proof.
move=> hK hHom.
have [G [_ hG]] := norm_class_derivative_field (hK 1%N).
pose D a := @continuous_multilinear_one_operator R X V (Z 1%N) N NV
  (ev 1%N) (ZN 1%N) (hZ 1%N) (G a).
have [_ hE] := essential_kernel_first_directional_derivative (D := D) (e i)
  hK hHom hG.
apply: (essentially_homogeneous_punctured_agreement _ hE)=> x hx.
apply: esym; apply: (coordinate_partial_valueE hNV).
by have := norm_differential_partial hN hNV (hG x hx) i.
Qed.

(** Source for [coordinate_partials_essential]: Federer 5.2.7, p. 542:
    D_(i_1) ... D_(i_r) K is essentially homogeneous of degree
    lambda - r. *)
Lemma coordinate_partials_essential (degree : R) (K : X -> V)
    (s : seq 'I_m) :
  norm_class_all_orders hN hNV punctured K ->
  is_essentially_homogeneous_kernel N degree K ->
  is_essentially_homogeneous_kernel N (degree - (size s)%:R)
    (coordinate_partials NV K s).
Proof.
move=> hK hHom; elim: s=> [|i s ih] /=; first by rewrite subr0.
rewrite -natr1 opprD addrA.
apply: coordinate_partial_essential=> //.
exact: coordinate_partials_smooth.
Qed.

(** Source for [coordinate_partials_positive_homogeneous]: Federer
    5.2.7, p. 541: if lambda - r < 0, then D_(i_1) ... D_(i_r) K is
    positively homogeneous of degree lambda - r. *)
Lemma coordinate_partials_positive_homogeneous (degree : R) (K : X -> V)
    (s : seq 'I_m) :
  norm_class_all_orders hN hNV punctured K ->
  is_essentially_homogeneous_kernel N degree K ->
  degree - (size s)%:R < 0 ->
  kernel_positively_homogeneous (degree - (size s)%:R)
    (coordinate_partials NV K s).
Proof.
move=> hK hHom hd.
apply: (essential_kernel_negative_degree_homogeneous hN hd).
exact: coordinate_partials_essential.
Qed.

(** Source for [partial_derivative_reflection]: Federer 3.1.1, p. 211:
    if G(-z) = c G(z) for z <> 0 and D_i G(x) = d, then
    D_i G(-x) = -c d. *)
Lemma partial_derivative_reflection (G : X -> V) (c : R) (x : X)
    (i : 'I_m) (d : V) :
  x != 0 -> (forall z, z != 0 -> G (- z) = c *: G z) ->
  has_norm_partial_derivative NV G x i d ->
  has_norm_partial_derivative NV G (- x) i (- c *: d).
Proof.
move=> hx hG hd eps heps.
have hc : 0 < `|c| + 1 by rewrite ltr_pwDr ?ltr01.
have [dl [hdl hb]] := hd (eps / (`|c| + 1)) (divr_gt0 heps hc).
have hNx : 0 < N x by rewrite inner_norm_gt0.
exists (Num.min dl (N x)); split; first by rewrite lt_min hdl hNx.
move=> t /andP [ht0 ht]; move: ht; rewrite lt_min=> /andP [htd htN].
have hz : x - t *: e i != 0.
  apply/negP=> /eqP hz; move: htN.
  have -> : x = t *: e i by apply/eqP; rewrite -subr_eq0 hz.
  rewrite (real_seminorm_scale hN.1) euclidean_coordinate_unit_norm.
  by rewrite mulr1 ltxx.
have hE1 : - x + t *: e i = - (x - t *: e i) by rewrite opprB addrC.
have hE2 : x - t *: e i = x + (- t) *: e i by rewrite scaleNr.
rewrite hE1 (hG _ hz) (hG _ hx) -scalerBr scalerA hE2.
have hq := hb (- t); rewrite normrN in hq.
have hq' := hq (introT andP (conj ht0 htd)).
have -> : t^-1 * c = - c * (- t)^-1 by rewrite invrN mulrNN mulrC.
rewrite -scalerA -scalerBr (real_seminorm_scale hNV.1) normrN.
have h0 := real_seminorm_nonnegative hNV.1
  ((- t)^-1 *: (G (x + - t *: e i) - G x) - d).
have hlt : `|c| * NV ((- t)^-1 *: (G (x + - t *: e i) - G x) - d) <=
    (`|c| + 1) * NV ((- t)^-1 *: (G (x + - t *: e i) - G x) - d).
  by rewrite ler_wpM2r // lerDl ler01.
apply: (le_lt_trans hlt).
by rewrite mulrC -ltr_pdivlMr.
Qed.

(** Source for [coordinate_partials_reflection]: Federer 3.1.1, p. 211,
    and 3.1.11, p. 223: if K(-z) = K(z) for z <> 0, then
      D_(i_1) ... D_(i_r) K(-z) = (-1)^r D_(i_1) ... D_(i_r) K(z). *)
Lemma coordinate_partials_reflection (K : X -> V) (s : seq 'I_m) :
  norm_class_all_orders hN hNV punctured K ->
  (forall z, z != 0 -> K (- z) = K z) ->
  forall z, z != 0 -> coordinate_partials NV K s (- z) =
    (-1) ^+ size s *: coordinate_partials NV K s z.
Proof.
move=> hK hR; elim: s=> [|i s ih] z hz /=; first by rewrite scale1r hR.
have hP := (open_class_partial_smooth i (coordinate_partials_smooth s hK)).2
  z hz.
apply: (coordinate_partial_valueE hNV).
have := partial_derivative_reflection hz ih hP.
by rewrite exprS mulN1r.
Qed.
End EssentialCoordinatePartials.
