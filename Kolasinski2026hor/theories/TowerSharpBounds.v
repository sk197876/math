(** Kolasiński, Remark 6.25, the sharp comparison of the full
    differential with the differentials of the coordinate partials.
    The proof inducts on the arity, currying off one final argument.
    Euclidean expansion and Cauchy--Schwarz contribute one square root
    of the source dimension at each differentiation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates EuclideanHomCompositionBound
  EuclideanCoordinateTopology InnerNorm InnerNormInequalities InnerMetric
  InnerProductUP HilbertFormCompactness RealNormUP NormMetric NormRegularity
  NormDifferentialUP NormOperatorNormUP ContinuousMultilinearSealed
  ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearCurrying
  ContinuousMultilinearLastContraction ConcatenatedFamilies MultilinearArguments
  TensorFamilyBasis
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityOmegaClasses RegularityJetBounds RegularityJetRecursion
  HolderConstant RealPower HoStatement HoScaledNormLaws HoScaledNormProduct
  HoJetPartials.
From MK2 Require Import HigherOrderEstimates TowerFullDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SharpBound.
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
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation JM j := (real_norm_metric_space
  (continuous_multilinear_norm_is_norm GY (hZ j))).
Local Notation partial U f s := (regularity_partial hY U f s).

(** Cauchy--Schwarz for the coordinate expansion of a Euclidean vector. *)
Fact euclidean_l1_le_sqrt_dimension (x : X) :
  \sum_i `|x i| <= Num.sqrt m%:R * NX x.
Proof.
pose a : X := [ffun i => `|x i|].
pose b : X := [ffun _ => 1].
have hpair : euclidean_inner_product a b = \sum_i `|x i|.
  rewrite /euclidean_inner_product; apply: eq_bigr => i _.
  by rewrite /a /b !ffunE mulr1.
have habs : NX a = NX x.
  apply: (@inner_norm_value R X _ hX a (NX x)).
    exact: inner_norm_nonnegative.
  rewrite inner_norm_sqr /euclidean_inner_product.
  apply: eq_bigr => i _; rewrite /a !ffunE.
  by rewrite -!expr2 -normrX ger0_norm ?sqr_ge0.
have hone : NX b = Num.sqrt m%:R.
  apply: (@inner_norm_value R X _ hX b _ (sqrtr_ge0 _)).
  rewrite sqr_sqrtr ?ler0n // /euclidean_inner_product.
  under eq_bigr do rewrite /b !ffunE mul1r.
  by rewrite sumr_const card_ord.
have h := inner_cauchy_upper hX a b.
by rewrite hpair habs hone [NX x * _]mulrC in h.
Qed.

(** The last coordinate of a tuple of basis words commutes with the
    argument-block decomposition used by currying. *)
Fact coordinate_arguments_join (j : nat) (s : {ffun 'I_j -> 'I_m})
    (i : 'I_m) :
  [ffun l => e (multilinear_arguments_join s [ffun _ : 'I_1 => i] l)] =
    multilinear_arguments_join [ffun l => e (s l)] [ffun _ => e i].
Proof.
apply/ffunP => l; case: (split_ordP l) => q ->.
- rewrite !ffunE !concatenate_family_l /= !ffunE.
  by [].
- rewrite !ffunE !concatenate_family_r /=.
  have hi : [ffun _ : 'I_1 => i] q = i by apply: ffunE.
  have hei : [ffun _ : 'I_1 => e i] q = e i by apply: ffunE.
  by rewrite hi hei.
Qed.

(** A multilinear form is bounded by the square root of the number of
    coordinate words times a uniform bound on all its coordinate values. *)
Fact tower_coordinate_bound (j : nat) :
  forall (z : Z j) (A : R), 0 <= A ->
    (forall s : {ffun 'I_j -> 'I_m},
      NY (ev j [ffun l => e (s l)] z) <= A) ->
    ZN j z <= Num.sqrt (m ^ j)%:R * A.
Proof.
elim: j => [|j ih] z A hA hvalues.
- have hempty (i : 'I_0) : 'I_m.
    by move: (valP i); rewrite ltn0.
  pose s : {ffun 'I_0 -> 'I_m} := [ffun i => hempty i].
  have hz : ZN 0 z <= A.
    apply: (multilinear_operator_least
      (continuous_multilinear_norm_laws (hZ 0) z) hA) => u.
    have hu : u = [ffun l => e (s l)].
      apply/ffunP => i; by move: (valP i); rewrite ltn0.
    by rewrite hu big_ord0 mulr1; exact: hvalues s.
  by rewrite expn0 sqrtr1 mul1r.
- rewrite -addn1 in z hvalues |- *.
  pose f := fun u : {ffun 'I_(j+1) -> X} => ev (j+1) u z.
  have hf : norm_bounded_multilinear NX NY f.
    split; first exact: continuous_multilinear_evaluation (hZ (j+1)) z.
    exists (ZN (j+1) z); split.
      exact: multilinear_operator_nonnegative
        (continuous_multilinear_norm_laws (hZ (j+1)) z).
    exact: multilinear_operator_bound
      (continuous_multilinear_norm_laws (hZ (j+1)) z).
  have [L [_ hL]] := continuous_multilinear_curry_exists GX (hZ j) hf.
  have hcol i : ZN j (L (e i)) <= Num.sqrt (m ^ j)%:R * A.
    apply: ih => // s; rewrite hL.
    have hs := hvalues (multilinear_arguments_join s [ffun _ : 'I_1 => i]).
    by rewrite /f -coordinate_arguments_join.
  pose C := Num.sqrt (m ^ j)%:R * A.
  have hC0 : 0 <= C by rewrite mulr_ge0 ?sqrtr_ge0.
  have hstep x : ZN j (L x) <= (Num.sqrt m%:R * C) * NX x.
    rewrite -{1}(euclidean_coordinate_expansion x) linear_sum.
    under eq_bigr do rewrite linearZ /=.
    apply: le_trans (@real_seminorm_sum R (Z j) (ZN j)
      (continuous_multilinear_norm_is_norm GY (hZ j)).1 _ _) _.
    under eq_bigr do rewrite (real_seminorm_scale
      (continuous_multilinear_norm_is_norm GY (hZ j)).1).
    apply: le_trans (ler_sum _ (fun i _ =>
      ler_wpM2l (normr_ge0 _) (hcol i))) _.
    have hs : \sum_i `|x i| * C <= (Num.sqrt m%:R * NX x) * C.
      rewrite -mulr_suml.
      apply: ler_wpM2r; first exact: hC0.
      exact: euclidean_l1_le_sqrt_dimension x.
    apply: le_trans hs _; rewrite -/C.
    have he : (Num.sqrt m%:R * NX x) * C =
      (Num.sqrt m%:R * C) * NX x by ring.
    by rewrite he.
  have hnorm : is_norm_operator_norm NX (ZN j) L (ZN (j+1) z).
    exact: (@continuous_multilinear_curry_norm R j X Y (Z j) NX NY
      (ev j) (ZN j) GX (hZ j) f (ZN (j+1) z) L
      (continuous_multilinear_norm_laws (hZ (j+1)) z) hL).
  have hle : ZN (j+1) z <= Num.sqrt m%:R * C.
    apply: (norm_operator_least hnorm).
      by rewrite mulr_ge0 ?sqrtr_ge0.
    exact: hstep.
  apply: le_trans hle _; rewrite /C addn1 expnS natrM sqrtrM ?ler0n //.
  by rewrite mulrA.
Qed.

Theorem mk2_6_25_full_derivative_sup_bound (U : set X) (f : X -> Y) x
    (p : nat) (A : R) :
  U x -> norm_class GX GY U f p.+1 ->
  (forall s, size s = p -> NH (D U (partial U f s) x) <= A) ->
  ZN p.+1 (regularity_jet hY U f p.+1 x) <=
    Num.sqrt (m ^ p.+1)%:R * A.
Proof.
move=> hx hf hA.
have hvalues (s : {ffun 'I_p.+1 -> 'I_m}) :
    NY (ev p.+1 [ffun l => e (s l)] (regularity_jet hY U f p.+1 x)) <= A.
  pose i := s ord_max.
  pose t : {ffun 'I_p -> 'I_m} :=
    [ffun l => s (widen_ord (leqnSn p) l)].
  pose w := [seq t l | l <- enum 'I_p].
  have hw : [seq s l | l <- enum 'I_p.+1] = rcons w i.
    rewrite enum_ordSr map_rcons -map_comp; congr rcons.
    by apply: eq_map => l /=; rewrite ffunE.
  have hsize : size w = p by rewrite /w size_map size_enum_ord.
  have hclass : norm_class GX GY U f (size w).+1 by rewrite hsize.
  rewrite -(@regularity_partial_word R m Y _ hY U f p.+1 s x hf hx) hw.
  apply: le_trans (mk2_6_25_last_partial_le i hclass hx) _.
  exact: hA w hsize.
have [hm | hm] := eqVneq m 0%N.
- have hvac (s : {ffun 'I_p.+1 -> 'I_m}) :
      NY (ev p.+1 [ffun l => e (s l)]
        (regularity_jet hY U f p.+1 x)) <= 0.
    have hi : (val (s ord_max) < 0)%N.
      by rewrite -hm; exact: valP (s ord_max).
    by rewrite ltn0 in hi.
  have hb := tower_coordinate_bound (A := 0) (lexx 0) hvac.
  rewrite mulr0 in hb.
  have hzero : Num.sqrt (m ^ p.+1)%:R * A = 0.
    by rewrite hm expnS mul0n sqrtr0 mul0r.
  rewrite hzero; exact: hb.
- have hmpos : (0 < m)%N by rewrite lt0n hm.
  pose i : 'I_m := Ordinal hmpos.
  have hA0 : 0 <= A.
    have h := hA (nseq p i) (size_nseq p i).
    exact: le_trans (inner_norm_nonnegative _ _) h.
  exact: tower_coordinate_bound hA0 hvalues.
Qed.

End SharpBound.
