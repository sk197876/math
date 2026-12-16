(** MK2, Lemma 6.27(g), p. 27. Pass from the gradient of each
    coordinate partial to the full higher differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates
  InnerNorm InnerMetric InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormDifferentialUP
  ContinuousMultilinearSealed ContinuousMultilinearUP ContinuousMultilinearNorm
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityOmegaClasses RegularityJetBounds
  HolderConstant RealPower HoStatement HoScaledNormLaws HoScaledNormProduct HoJetPartials.
From MK2 Require Import HigherOrderEstimates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullDerivative.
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
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation JM j := (real_norm_metric_space (continuous_multilinear_norm_is_norm GY (hZ j))).
Local Notation partial U f s := (regularity_partial hY U f s).

(** The constant is an explicit dimension-dependent upper bound.
    The same argument applies to values and to their differences. *)
Theorem mk2_6_27_jet_scaled_bound (U : set X) (f : X -> Y)
    (K : set T) (x0 : T) p (t delta G : R) :
  K x0 -> K `<=` U -> 0 < t ->
  norm_class GX GY U f p.+1 ->
  (forall s, size s = p -> (@ho_scaled_norm R T TH NH
    (D U (partial U f s)) K t delta <= G%:E)%E) ->
  (@ho_scaled_norm R T (JM p.+1) (ZN p.+1)
    (regularity_jet hY U f p.+1) K t delta <= (((m%:R : R) ^+ p.+1) ^+ 2 * G)%:E)%E.
Proof.
move=> hx0 hKU ht hf hG.
have hWord s : size s = p.+1 -> exists ab : R * R,
    (forall x, K x -> NY (partial U f s x) <= ab.1) /\
    is_holder_bound K (partial U f s : T -> TY) delta ab.2 /\
    ab.1 + real_power t delta * ab.2 <= G.
  case/lastP: s=> [|s i] // hs.
  have hSize : size s = p by move: hs; rewrite size_rcons=> -[].
  have hf' : norm_class GX GY U f (size s).+1 by rewrite hSize.
  pose v := D U (partial U f s).
  pose S := @ho_scaled_norm R T TH NH v K t delta.
  have hS0 : (0 <= S)%E.
    apply: le_trans (_ : ((NH (v x0))%:E <= _)%E); first by rewrite lee_fin inner_norm_nonnegative.
    exact: (@ho_scaled_norm_ge_value R T TH NH v K t delta x0 hx0).
  have hBound := hG s hSize.
  have hFin : S \is a fin_num by rewrite (ge0_fin_numE hS0); exact: le_lt_trans hBound (ltry _).
  have hExact : S = (fine S)%:E := esym (fineK hFin).
  have [a [b [ha [hb [hab [hv hHolder]]]]]] :=
    @ho_scaled_norm_parts R T H _ hH K v t delta (fine S) x0 hx0 ht hExact.
  exists (a,b); split=> [x hx|]; simpl.
    rewrite (@mk2_6_25_last_partial_value R m k U f s i x hf' (@hKU x hx)).
    exact: le_trans (mk2_6_25_coordinate_value_le (v x) i) (hv x hx).
  split; last by rewrite -hab -lee_fin -hExact.
  split=> // x y hx hy.
  rewrite inner_metric_distanceE (@mk2_6_25_last_partial_value R m k U f s i x hf' (@hKU x hx))
    (@mk2_6_25_last_partial_value R m k U f s i y hf' (@hKU y hy)).
  have eSub : (v x - v y) (e i) = v x (e i) - v y (e i) by [].
  rewrite -eSub.
  apply: le_trans (mk2_6_25_coordinate_value_le (v x-v y) i) _.
  by have h := hHolder.2 x y hx hy; rewrite inner_metric_distanceE in h.
pose I := {ffun 'I_p.+1 -> 'I_m}.
pose word (w : I) := [seq w i | i <- enum 'I_p.+1].
have hSize w : size (word w) = p.+1 by rewrite /word size_map size_enum_ord.
pose pair w := sval (constructive_indefinite_description (hWord (word w) (hSize w))).
have hpair w := svalP (constructive_indefinite_description (hWord (word w) (hSize w))).
have h := @ho_jet_scaled_partials R m Y _ hY U K f p.+1 t delta
  (fun w => (pair w).1) (fun w => (pair w).2) hf hKU (ltW ht)
  (fun w => (hpair w).1) (fun w => (hpair w).2.1).
apply: le_trans h _; rewrite lee_fin.
have hsum : (\sum_(w : I) ((pair w).1 + real_power t delta * (pair w).2)) <=
    \sum_(w : I) G.
  apply: ler_sum=> w _; exact: (hpair w).2.2.
have hb := @ler_wpM2l R (m ^ p.+1)%:R (ler0n R _) _ _ hsum.
have eSum : (\sum_(w : I) G) = (m ^ p.+1)%:R * G.
  by rewrite sumr_const card_ffun !card_ord mulr_natl.
rewrite eSum natrX mulrA in hb.
by rewrite expr2 natrX.
Qed.
End FullDerivative.
