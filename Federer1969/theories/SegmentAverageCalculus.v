(** Federer (1969), 5.2.15, pp. 555–556: the fundamental theorem
    along a segment used for the equation of the difference quotients
    in the case q = 2,
    nu (DG[psi(x + nu^-1 e_i)] - DG[psi(x)]) =
      int_0^1 <psi_nu(x), DDG[phi_nu(t, x)]> dL^1 t.
    For G of class 2 on an open set containing the segment from a to
    a + v, <w, DG(a + v)> - <w, DG(a)> is the average over
    0 <= t <= 1 of <w o v, D^2 G(a + t v)>, with w in the first and
    v in the second slot. The proof uses the recursive differentials
    of 3.1.11, pp. 218–219, and the fundamental theorem for curves
    used in 3.1.11, pp. 220–221. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormDifferentialFiniteCalculus NormClassOneUP NormClassHigherUP
  NormClassHigherFields NormHigherDifferentialUP NormHigherDifferential
  NormHigherDifferentialFields NormDifferentialAffineLine
  NormClassZeroPostcompose ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearEvaluationBound MultilinearSuccessorArguments
  ConcatenatedFamilies MultilinearArguments NormHigherCurveDerivativeUP
  PartialFunctionUP PartialFunctionExtensionSealed NormedStieltjesUP
  NormedCurveFundamentalTheorem NormRegularity ContinuousMultilinearSealed
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerProductUP InnerNorm HilbertFormCompactness ProductInner
  RegularityStatement SegmentAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [segment_successor_pair]: the two slots of a second
    differential in the recursion of 3.1.11, p. 219, as used in
    Federer 5.2.15, p. 555. *)
Lemma segment_successor_pair (T : Type) (w v : T) :
  multilinear_successor_arguments [ffun j : 'I_1 => tnth [tuple w] j] v =
    [ffun j : 'I_2 => tnth [tuple w; v] j].
Proof.
apply/ffunP=> i.
rewrite /multilinear_successor_arguments /multilinear_arguments_cast ffunE
  /multilinear_arguments_join ffunE /concatenate_family.
case: splitP=> j /= hj; rewrite !ffunE.
- have hj0 : j = ord0 by apply: val_inj; case: j {hj}=> [[]].
  have hi0 : i = ord0 by apply: val_inj; rewrite /= hj hj0.
  by rewrite hj0 hi0.
- have hj0 : j = ord0 by apply: val_inj; case: j {hj}=> [[]].
  have hi1 : i = ord_max by apply: val_inj; rewrite /= hj hj0.
  by rewrite hi1.
Qed.

Section SegmentJet.
Variable R : realType.
Variable X : lmodType R.
Variable NX : X -> R.
Hypothesis hNX : is_real_norm NX.
Local Notation NY := (fun s : R^o => `|s|).
Local Notation hNY := (@scalar_absolute_value_norm R).
Variable Z : nat -> lmodType R.
Variable ev : forall k, {ffun 'I_k -> X} -> Hom (Z k) R^o.
Variable ZN : forall k, Z k -> R.
Hypothesis hZ : forall k,
  is_continuous_multilinear_space NX NY (@ev k) (@ZN k).
Variables (A : X -> Prop) (f : X -> R^o).
Local Notation J k := (@PartialFunctionExtension.value X (Z k)
  (@norm_higher_differential R X R^o NX NY hNX hNY Z ev ZN hZ A f k) 0).

(** Source for [segment_jet_value]: the total representative of
    D^k f agrees with every actual value, Federer 3.1.11,
    pp. 218–219, as used in 5.2.15, p. 555. *)
Lemma segment_jet_value k x z :
  has_norm_higher_differential NX ev ZN A f k x z -> J k x = z.
Proof.
move=> h.
have hg := (@norm_higher_differential_graph R X R^o NX NY hNX hNY Z ev ZN hZ
  A f k x z).2 h.
exact: (@PartialFunctionExtension.laws _ _ _ 0 _ _ hg).
Qed.

(** Source for [segment_jet_difference]: Federer 5.2.15, p. 556,
    the fundamental theorem along the segment from a to a + v for
    the first differential of a map of class 2. *)
Theorem segment_jet_difference (a v w : X) :
  norm_class_higher NX NY ev ZN A f 2 ->
  (forall t, 0 <= t <= 1 -> A (a + t *: v)) ->
  @ev 1%N [ffun j => tnth [tuple w] j] (J 1%N (a + v)) -
    @ev 1%N [ffun j => tnth [tuple w] j] (J 1%N a) =
  segment_average
    (fun t => @ev 2%N [ffun j => tnth [tuple w; v] j] (J 2%N (a + t *: v))).
Proof.
move=> hf hseg.
have [D [hD hc]] := @norm_class_higher_fields R X R^o NX NY hNX hNY
  Z ev ZN hZ A f 2 hf.
have hJ k x : (k <= 2)%N -> A x -> J k x = D k x.
  by move=> hk hx; apply: segment_jet_value; exact: hD.
pose u1 := [ffun j : 'I_1 => tnth [tuple w] j].
pose u2 := [ffun j : 'I_2 => tnth [tuple w; v] j].
pose B := fun s : R => A (a + s *: v).
pose F := fun s : R => @ev 1%N u1 (D 1%N (a + s *: v)).
pose G := fun s : R => @ev 2%N u2 (D 2%N (a + s *: v)).
have hDiff t : B t -> has_norm_differential NY NY B F t
    (scalar_coefficient_linear_map (G t)).
  move=> ht.
  have [L [hL he]] := @norm_higher_differential_field_step_elim
    R X R^o NX hNX Z ev ZN A f 1%N (D 1%N) (a + t *: v) (D 2%N (a + t *: v))
    (hD 1%N isT) (hD 2%N isT _ ht).
  have hNi := continuous_multilinear_norm_is_norm hNY (@hZ 1%N).
  have hline := norm_differential_along_affine_line hNX hNi hL.
  have hb := continuous_multilinear_evaluation_bounded hNX (@hZ 1%N) u1.
  have hd := norm_differential_postcompose hNY hline hb.
  have hcmp : hom_comp (@ev 1%N u1)
      (hom_comp L (scalar_coefficient_linear_map v)) =
      scalar_coefficient_linear_map (G t).
    apply: hom_ext=> s; rewrite !hom_compE.
    change (@ev 1%N u1 (L (s *: v)) = s *: G t).
    by rewrite !linearZ /= he segment_successor_pair.
  by rewrite hcmp in hd.
have hGc : norm_class_zero NY NY B G.
  have hp := @norm_class_zero_along_affine_line R X (Z 2%N) NX (@ZN 2%N)
    hNX A (D 2%N) a v (hc 2%N isT).
  have hb := continuous_multilinear_evaluation_bounded hNX (@hZ 2%N) u2.
  exact: (@norm_class_zero_postcompose R R^o (Z 2%N) R^o NY (@ZN 2%N) NY
    (continuous_multilinear_norm_is_norm hNY (@hZ 2%N))
    B (fun s => D 2%N (a + s *: v)) (@ev 2%N u2) hp hb).
have hFTC := @normed_curve_fundamental_theorem R R^o NY hNY B F G 0 1 ler01
  hseg hDiff hGc.
have hreg : segment_regular G by exists B; split.
have hav := segment_average_unique hreg hFTC.
have hseg0 : A a by have := hseg 0; rewrite scale0r addr0 lexx ler01; apply.
have hseg1 : A (a + v) by have := hseg 1; rewrite scale1r lexx ler01; apply.
rewrite (hJ 1%N _ isT hseg1) (hJ 1%N _ isT hseg0).
have -> : segment_average
    (fun t => @ev 2%N u2 (J 2%N (a + t *: v))) = segment_average G.
  by apply: segment_average_ext=> t ht; rewrite /G hJ //; exact: hseg.
by rewrite hav /F scale1r scale0r addr0.
Qed.
End SegmentJet.

Section SegmentRegularity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation GP := (inner_norm_real_norm hP).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [segment_regularity_first_difference]: Federer 5.2.15,
    p. 556, the equation
    <w, DG(a + v)> - <w, DG(a)> = int_0^1 <w o v, D^2 G(a + t v)> dt
    for the integrand G of class 2 on V and the segment from a to
    a + v in V. *)
Theorem segment_regularity_first_difference (V : set P) (G : P -> R^o)
    (a v w : P) :
  norm_class GP GS V G 2 ->
  (forall t, 0 <= t <= 1 -> V (a + t *: v)) ->
  regularity_first V G w (a + v) - regularity_first V G w a =
    segment_average (fun t => regularity_second V G w v (a + t *: v)).
Proof. exact: segment_jet_difference. Qed.
End SegmentRegularity.

Section SegmentClassOne.
Variable R : realType.
Variable X : lmodType R.
Variable NX : X -> R.
Hypothesis hNX : is_real_norm NX.
Local Notation NY := (fun s : R^o => `|s|).
Local Notation hNY := (@scalar_absolute_value_norm R).
Variables (A : X -> Prop) (f : X -> R^o) (D : X -> Hom X R^o).
Hypothesis hD : is_norm_class_one_field NX NY A f D.

(** Source for [segment_class_one_line_continuous]: the derivative
    of a class-one map in a fixed direction is continuous along the
    line through a in direction v, Federer 3.1.1, p. 210, as used in
    5.2.15, p. 556. *)
Lemma segment_class_one_line_continuous (a v : X) :
  norm_class_zero NY NY (fun s : R => A (a + s *: v))
    (fun t => D (a + t *: v) v).
Proof.
move=> s hs; split.
  exact: ((@norm_class_zero_along_affine_line R X R^o NX NY hNX A f a v
    (norm_class_one_zero hD)) s hs).1.
move=> e he.
have hv0 := real_seminorm_nonnegative hNX.1 v.
have hden : 0 < NX v + 1 by rewrite ltr_wpDl.
have he' : 0 < e / (2 * (NX v + 1)) by rewrite divr_gt0 // mulr_gt0.
have [d [hd hc]] := norm_class_one_continuity hD hs he'.
exists (d / (NX v + 1)); split; first by rewrite divr_gt0.
move=> u hu hud.
have hpt : a + (s + u) *: v = (a + s *: v) + u *: v.
  by rewrite scalerDl addrA.
have hsm : NX (u *: v) < d.
  rewrite (real_seminorm_scale hNX.1).
  have hud' : `|u| * (NX v + 1) < d by rewrite -ltr_pdivlMr.
  apply: le_lt_trans hud'; apply: ler_wpM2l; first exact: normr_ge0.
  by rewrite lerDl ler01.
have hA : A ((a + s *: v) + u *: v) by rewrite -hpt.
have hb := hc _ hA hsm v.
rewrite hpt; apply: le_lt_trans hb _.
have hlt : NX v < 2 * (NX v + 1) by lra.
have hE : e = e / (2 * (NX v + 1)) * (2 * (NX v + 1)).
  by rewrite divfK // gt_eqF // mulr_gt0.
by rewrite [X in _ < X]hE ltr_pM2l.
Qed.

(** Source for [segment_class_one_regular]: the derivative of a
    class-one map along a segment in its domain is continuous on a
    neighbourhood of [0, 1], Federer 3.1.1, p. 210, as used in
    5.2.15, p. 556. *)
Lemma segment_class_one_regular (a v : X) :
  (forall t, 0 <= t <= 1 -> A (a + t *: v)) ->
  segment_regular (fun t => D (a + t *: v) v).
Proof.
move=> hseg; exists (fun s : R => A (a + s *: v)); split=> //.
exact: (@segment_class_one_line_continuous a v).
Qed.

(** Source for [segment_class_one_difference]: the fundamental
    theorem along a segment for a class-one map, Federer 3.1.11,
    pp. 220–221, as used in 5.2.15, p. 556:
    f(a + v) - f(a) = int_0^1 Df(a + t v)(v) dt. *)
Theorem segment_class_one_difference (a v : X) :
  (forall t, 0 <= t <= 1 -> A (a + t *: v)) ->
  f (a + v) - f a = segment_average (fun t => D (a + t *: v) v).
Proof.
move=> hseg.
pose B := fun s : R => A (a + s *: v).
have hDiff t : B t -> has_norm_differential NY NY B
    (fun s => f (a + s *: v)) t
    (scalar_coefficient_linear_map (D (a + t *: v) v)).
  move=> ht.
  have hline := norm_differential_along_affine_line hNX hNY
    (norm_class_one_differential hD ht).
  have hcmp : hom_comp (D (a + t *: v)) (scalar_coefficient_linear_map v) =
      scalar_coefficient_linear_map (D (a + t *: v) v).
    apply: hom_ext=> s; rewrite hom_compE.
    change (D (a + t *: v) (s *: v) = s *: D (a + t *: v) v).
    by rewrite linearZ.
  by rewrite hcmp in hline.
have hFTC := @normed_curve_fundamental_theorem R R^o NY hNY B
  (fun s => f (a + s *: v)) (fun t => D (a + t *: v) v) 0 1 ler01 hseg
  hDiff (@segment_class_one_line_continuous a v).
rewrite (segment_average_unique (segment_class_one_regular hseg) hFTC).
by rewrite scale1r scale0r addr0.
Qed.

(** Source for [segment_class_one_backward_difference]: Federer
    5.2.15, p. 556, f(x - h) - f(x) = - int_0^1 Df(x - t h)(h) dt
    for a class-one map f whose domain contains the segment from x
    to x - h. *)
Theorem segment_class_one_backward_difference (x h : X) :
  (forall t, 0 <= t <= 1 -> A (x - t *: h)) ->
  f (x - h) - f x = - segment_average (fun t => D (x - t *: h) h).
Proof.
move=> hseg.
have hseg' t : 0 <= t <= 1 -> A (x + t *: (- h)).
  by move=> ht; rewrite scalerN; exact: hseg.
rewrite (segment_class_one_difference hseg').
have -> : segment_average (fun t => D (x - t *: h) h) =
    segment_average (fun t => -1 * D (x + t *: - h) (- h)).
  by apply: segment_average_ext=> t _; rewrite scalerN linearN mulN1r opprK.
by rewrite (segment_average_scale _ (segment_class_one_regular hseg'))
  mulN1r opprK.
Qed.
End SegmentClassOne.
