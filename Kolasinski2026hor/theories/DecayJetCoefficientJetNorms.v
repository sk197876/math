(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    The coordinate bounds on an averaged scalar slot control its
    full higher differential and its Hölder constant. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ScalarInnerProduct
  InnerNorm InnerMetric CoveringFamilyUP HilbertFormCompactness RealNormUP NormRegularity
  RegularityStatement HoOrderBound HoJetPartials ContinuousMultilinearSealed HolderConstant RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetCoefficientJetNorms.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation SP := (scalar_inner_productP R).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NS := (inner_norm SP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GS := (inner_norm_real_norm SP).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation jet U f j := (@regularity_jet R m R^o _ SP U f j).
Local Notation word j t := ([seq t i | i <- enum 'I_j]).
Variables (U K : set X) (s delta : R) (f : X -> R^o).
Variables (j : nat) (B : R).

Theorem mk2_10_5_averaged_slot_jet_norms :
  0 < s -> 0 <= B -> K `<=` U -> norm_class GX GS U f j ->
  (forall w : seq 'I_m, size w=j -> ho_size_bound SP K s delta (regularity_partial SP U f w) B) ->
  let C := (m^j)%N%:R * #|{: {ffun 'I_j -> 'I_m}}|%:R * B in
  (forall x, K x -> ZN j (jet U f j x) <= C) /\
  forall x y : T, K x -> K y -> ZN j (jet U f j x-jet U f j y) <=
    (C/real_power s delta)*real_power (mdist x y) delta.
Proof.
move=> s0 B0 in_U smooth partials C.
pose r := real_power s delta.
have r0 : 0 < r := real_power_strictly_positive delta s0.
have word_size (a : {ffun 'I_j -> 'I_m}) : size (word j a)=j.
  by rewrite size_map size_enum_ord.
have magnitude w : size w=j ->
  (forall x, K x -> NS (regularity_partial SP U f w x) <= B) /\
  is_holder_bound (K : set T) (regularity_partial SP U f w : T -> inner_metric_space SP)
    delta (B/r).
  move=> wj; have [a [h [a0 [value [[h0 holder] sum_cap]]]]] := partials w wj.
  have a_cap : a <= B.
    apply: le_trans _ sum_cap.
    by rewrite lerDl mulr_ge0 ?real_power_nonnegative.
  have h_cap : h <= B/r.
    rewrite ler_pdivlMr // mulrC.
    by apply: le_trans _ sum_cap; rewrite lerDr.
  split; first by move=> x near; exact: le_trans (value x near) a_cap.
  split; first exact (divr_ge0 B0 (ltW r0)).
  move=> x y Xk Yk.
  exact: (le_trans (holder x y Xk Yk)
    (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ h_cap)).
have nonnegative : 0 <= (m^j)%N%:R :> R := ler0n R _.
have collect (a : {ffun 'I_j -> 'I_m} -> R) b :
    (forall t, a t <= b) -> \sum_t a t <= #|{: {ffun 'I_j -> 'I_m}}|%:R*b.
  move=> cap; apply: (@le_trans _ _ (\sum_(t : {ffun 'I_j -> 'I_m}) b)).
    by apply: ler_sum=> t _; exact: cap.
  by rewrite sumr_const mulr_natl.
split.
- move=> x near.
  have jet_bound := @ho_jet_norm_partials R m R^o _ SP U f j x smooth (in_U x near).
  apply: le_trans jet_bound _.
  rewrite /C -mulrA.
  apply: (@ler_wpM2l R _ nonnegative).
  apply: collect=> t.
  exact: (magnitude (word j t) (word_size t)).1.
move=> x y Kx Ky.
have jet_bound := @ho_jet_difference_partials R m R^o _ SP U f j x y smooth (in_U x Kx) (in_U y Ky).
apply: le_trans jet_bound _.
have rearrange : C/r*real_power (mdist x y) delta =
    (m^j)%N%:R*(#|{: {ffun 'I_j -> 'I_m}}|%:R*(B/r*real_power (mdist x y) delta)) by rewrite /C; ring.
rewrite rearrange.
apply: (@ler_wpM2l R _ nonnegative).
apply: collect=> t.
have h := (magnitude (word j t) (word_size t)).2.2 x y Kx Ky.
by rewrite inner_metric_distanceE in h.
Qed.

End DecayJetCoefficientJetNorms.
