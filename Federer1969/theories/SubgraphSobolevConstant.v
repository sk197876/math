(** Federer (1969), 4.5.9(31), p. 486.
    Uniqueness of the constant subtracted in the global Sobolev
    estimate and its value for compactly supported or integer-valued
    data. Each assertion uses only the integrability of the remainder. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric HilbertFormCompactness EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  DenseMinkowskiInfinite RealNormUP NormMetric VitaliNonmeasurableSet
  MeasureUP MeasureBasic MeasureSplit MeasureGauge MeasureLpFiniteFibres
  PartialFunctionUP TotalScalarLpUP TotalScalarLpLattice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevConstant.
Variable R : realType.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation abs := (fun a : R => `|a|).

(** Source for [subgraph_sobolev_remainder_superlevel_finite]: a
    positive superlevel of the remainder in Federer 4.5.9(31) has
    finite measure, by 2.4.12, p. 87. *)
Local Lemma subgraph_sobolev_remainder_superlevel_finite (p t : R) (u : X -> R) :
  total_scalar_lp Leb p%:E u -> 0 < t ->
  (Leb [set x | (t < `|u x|)%R] < +oo)%E.
Proof.
move=> hu ht.
have hMember := (total_scalar_lp_finite_equivalence hLeb p u).1 hu.
have hFinite := @measure_lp_positive_superlevel_finite R X R^o abs
  (scalar_absolute_value_norm R) Leb hLeb p t (total_scalar_function u) hMember ht.
apply: le_lt_trans _ hFinite.
apply: (measure_mono hLeb) => x hx.
by exists (u x); split=> //; rewrite lte_fin.
Qed.

(** Source for [federer_4_5_9_31_constant_unique]: the constant in
    Federer 4.5.9(31) is unique. The difference of two candidates
    would be a nonzero constant in the same finite-exponent Lebesgue
    space on the whole Euclidean space. *)
Theorem federer_4_5_9_31_constant_unique (p : R) (f : X -> R) (c d : R) :
  total_scalar_lp Leb p%:E (fun x => f x - c) ->
  total_scalar_lp Leb p%:E (fun x => f x - d) -> c = d.
Proof.
move=> hc hd; case: (eqVneq c d) => // hcd.
have hSub := total_scalar_lp_subtract hLeb hd hc.
have e x : f x - d - (f x - c) = c - d by ring.
have eFun : (fun x => f x - d - (f x - c)) = (fun _ => c - d).
  exact: (funext e).
rewrite eFun in hSub.
have hPos : 0 < `|c - d| by rewrite normr_gt0 subr_eq0.
have ht : 0 < `|c - d| / 2 by rewrite divr_gt0 // ltr0n.
have hlt : `|c - d| / 2 < `|c - d| by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hFinite := subgraph_sobolev_remainder_superlevel_finite hSub ht.
have eSet : [set _ : X | `|c - d| / 2 < `|c - d|] = setT.
  by apply/seteqP; split=> x _.
by move: hFinite; rewrite eSet (positive_euclidean_whole_volume_infinite R hn) ltxx.
Qed.

(** Source for [federer_4_5_9_31_compact_constant]: the constant in
    Federer 4.5.9(31) is zero when the support of f is compact. Its
    complement has infinite Lebesgue measure. *)
Theorem federer_4_5_9_31_compact_constant (p : R) (f : X -> R) (c : R)
    (K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) :
  compact K -> (forall x : X, ~ K x -> f x = 0) ->
  total_scalar_lp Leb p%:E (fun x => f x - c) -> c = 0.
Proof.
move=> hK hOff hc; case: (eqVneq c 0) => // hnz.
have hc0 : 0 < `|c| by rewrite normr_gt0.
have ht : 0 < `|c| / 2 by rewrite divr_gt0 // ltr0n.
have hlt : `|c| / 2 < `|c| by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hFinite := subgraph_sobolev_remainder_superlevel_finite hc ht.
have hOutside : (Leb (~` K) < +oo)%E.
  apply: le_lt_trans _ hFinite.
  apply: (measure_mono hLeb) => x hx.
  by rewrite /= (hOff x hx) sub0r normrN.
have hCompact := @euclidean_distribution_measure_compact_finite R n K hK.
have hCover : setT `<=` K `|` ~` K.
  by move=> x _; case: (pselect (K x)); [left | right].
have hWhole := @measure_binary_cover R X Leb hLeb _ _ _ hCover.
have hSum : (Leb K + Leb (~` K) < +oo)%E by exact: lte_add_pinfty.
by move: (le_lt_trans hWhole hSum); rewrite (positive_euclidean_whole_volume_infinite R hn) ltxx.
Qed.

(** Source for [federer_4_5_9_31_integer_constant]: the constant
    in Federer 4.5.9(31) is integer-valued for integer-valued data.
    A noninteger lies at a positive distance from all integer
    values, which would give a superlevel of infinite measure. *)
Theorem federer_4_5_9_31_integer_constant (p : R) (f : X -> R) (c : R) :
  (forall x, real_integers (f x)) ->
  total_scalar_lp Leb p%:E (fun x => f x - c) -> real_integers c.
Proof.
move=> hf hc; case: (pselect (real_integers c)) => // hnz.
pose k := Num.floor c.
have /andP [hLo hHi] := Num.Theory.floor_itv c.
have hStrict : k%:~R < c.
  case: (ltP (k%:~R : R) c)=> // h; exfalso; apply: hnz; exists k.
  apply/eqP; by rewrite eq_le hLo h.
pose t := Num.min (c-k%:~R) ((k+1)%:~R-c) / 2.
have hOne : (k + 1)%:~R = 1 + k%:~R :> R by rewrite intrD addrC.
have hMin : 0 < Num.min (c-k%:~R) ((k+1)%:~R-c).
  by rewrite lt_min; apply/andP; split; lra.
have hPos : 0 < t by rewrite /t divr_gt0 ?ltr0n.
have hHalf : t < Num.min (c-k%:~R) ((k+1)%:~R-c).
  by rewrite /t ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hSmallLo : t < c-k%:~R by apply: lt_le_trans hHalf _; rewrite ge_min lexx.
have hSmallHi : t < (k+1)%:~R-c by apply: lt_le_trans hHalf _; rewrite ge_min lexx orbT.
have hBound x : t < `|f x - c|.
  case: (ltP t `|f x-c|)=> //; rewrite ler_norml => /andP [h1 h2].
  exfalso.
  have [j hj] := hf x.
  apply: (@real_integers_not_between R k j).
  - rewrite -hj; lra.
  - rewrite -hj; lra.
have eSet : [set x : X | t < `|f x - c|] = setT.
  by apply/seteqP; split=> x _; [exact: I | exact: hBound].
by move: (subgraph_sobolev_remainder_superlevel_finite hc hPos);
  rewrite eSet (positive_euclidean_whole_volume_infinite R hn) ltxx.
Qed.

End SobolevConstant.
