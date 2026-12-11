(** Federer (1969), 5.2.15(7), p. 554, order zero of the Hölder
    conditions on the differentials: a function h of class 0 on U whose
    Hölder constants h_delta(h | K) are finite for the compact subsets
    K of U satisfies the condition of [is_holder_jet_class] with j = 0,
    since D^0 h(x) is the value h(x) and its Hilbert length (1.10.6,
    p. 47) is |h(x)|. Local Hölder bounds on balls suffice, by
    [holder_constant_compact_local]. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP NormClassOneUP NormRegularity
  NormHigherDifferentialUP ContinuousMultilinearUP ContinuousMultilinearSealed
  InnerMetric RealPower
  HolderConstant HolderConstantCalculus SobolevHilbertDifferential
  EllipticDifferentialHilbertInner EuclideanStiefelInnerSplitting
  CoveringFamilyUP HolderLocalCompact RegularityStatement
  RegularityJetPartials RegularityJetRecursion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityJetZero.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X W NX NW GX GW).
Local Notation ev :=
  (fun j => @ContinuousMultilinear.evaluation R j X W NX NW GX GW).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X W NX NW GX GW).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X W NX NW GX GW).
Local Notation e := (@coordinate_basis R m).
Local Notation Dp := (regularity_partial hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).
Local Notation J := (regularity_jet hC).
Local Notation len j z := (@regularity_jet_length R m W C hC j z).

(** Source for [regularity_jet_zero_value]: D^0 h(a) is the value
    h(a), Federer 3.1.11, p. 218. *)
Lemma regularity_jet_zero_value (U : set X) (h : X -> W)
    (s : {ffun 'I_0 -> 'I_m}) a :
  norm_class GX GW U h 0 -> U a ->
  ev 0%N [ffun l => e (s l)] (J U h 0 a) = h a.
Proof.
move=> hh ha.
rewrite -(@regularity_partial_word R m W C hC U h 0 s a hh ha).
have -> : [seq s l | l <- enum 'I_0] = [::] by rewrite enum_ord0.
exact: regularity_partial_value.
Qed.

(** Source for [regularity_jet_zero_length]: the Hilbert length of
    D^0 h(x) - D^0 h(y) is |h(x) - h(y)|, Federer 1.10.6, p. 47. *)
Lemma regularity_jet_zero_length (U : set X) (h : X -> W) x y :
  norm_class GX GW U h 0 -> U x -> U y ->
  len 0%N (J U h 0 x - J U h 0 y) = NW (h x - h y).
Proof.
move=> hh hx hy.
have hsq := regularity_jet_length_sq (J U h 0 x - J U h 0 y).
have hterm (s : {ffun 'I_0 -> 'I_m}) :
    NW (ev 0%N [ffun l => e (s l)] (J U h 0 x - J U h 0 y)) ^+ 2 =
    NW (h x - h y) ^+ 2.
  by rewrite regularity_hom_valueB !regularity_jet_zero_value.
rewrite (eq_bigr _ (fun s _ => hterm s)) sumr_const card_ffun !card_ord
  fact0 invr1 mul1r mulr1n in hsq.
have h0 : 0 <= len 0%N (J U h 0 x - J U h 0 y).
  exact: sqrtr_ge0.
apply/eqP; rewrite -(@eqrXn2 _ 2) // ?hsq //.
exact: inner_norm_nonnegative.
Qed.

(** Source for [regularity_holder_jet_zero]: Federer 5.2.15(7),
    p. 554, with j = 0: the Hölder condition on D^0 h is that on h. *)
Lemma regularity_holder_jet_zero (U : set X) (h : X -> W) (delta : R) :
  norm_class GX GW U h 0 ->
  (forall K : set T, compact K -> K `<=` U ->
    (holder_constant K (h : T -> TW) delta < +oo)%E) ->
  is_holder_jet_class hC U h 0 delta.
Proof.
move=> hh hK; split=> //.
have [B [hB [hLen _]]] := @elliptic_differential_hilbert_inner_exists R X W
  (Z 0%N) (@euclidean_inner_product R m) C hX hC m 0%N e
  (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)
  (ev 0%N) (ZN 0%N) (hZ 0%N).
exists B, hB; split=> // K hKc hKU.
apply: le_lt_trans (hK K hKc hKU).
apply: holder_constant_compare=> c [hc hb]; split=> // x y hx hy.
rewrite inner_metric_distanceE hLen.
have -> : sobolev_hilbert_differential_length hC e (ev 0%N)
    (J U h 0 x - J U h 0 y) = len 0%N (J U h 0 x - J U h 0 y) by [].
rewrite regularity_jet_zero_length; [|exact: hh|exact: hKU|exact: hKU].
exact: hb x y hx hy.
Qed.

(** Source for [regularity_holder_jet_zero_local]: Federer 5.2.15,
    p. 555, the conclusion holds when it holds near each point of U:
    finite Hölder constants on balls about the points of U. *)
Lemma regularity_holder_jet_zero_local (U : set X) (h : X -> W)
    (delta : R) :
  0 < delta -> norm_class GX GW U h 0 ->
  (forall b, U b -> exists r, 0 < r /\
    (holder_constant (metric_open_ball (b : T) r) (h : T -> TW) delta
      < +oo)%E) ->
  is_holder_jet_class hC U h 0 delta.
Proof.
move=> hd hh hloc; apply: regularity_holder_jet_zero=> // K hK hKU.
exact: (@holder_constant_compact_local R T TW U h delta hd hloc K hK hKU).
Qed.

(** Source for [regularity_holder_jet_class_partials]: Federer
    5.2.15(7), p. 554: f belongs to the class of (7) of order j when f
    is of class j on U and the partial derivatives D_s f of order j
    satisfy Hölder conditions on the compact subsets of U; by 3.1.11,
    p. 223, the D_s f determine D^j f. *)
Lemma regularity_holder_jet_class_partials (j : nat) (U : set X)
    (h : X -> W) (delta : R) :
  norm_class GX GW U h j ->
  (forall s : seq 'I_m, size s = j ->
    forall K : set T, compact K -> K `<=` U ->
      (holder_constant K (Dp U h s : T -> TW) delta < +oo)%E) ->
  is_holder_jet_class hC U h j delta.
Proof.
elim: j h=> [|j ih] h hh hs.
  apply: regularity_holder_jet_zero=> // K hK hKU.
  rewrite -(holder_constant_agree (S := K) (f := (Dp U h [::] : T -> TW))).
    exact: hs.
  move=> x hx.
  apply: (@regularity_partial_value R m W C hC U h [::] x (h x)).
  by split=> //; exact: hKU.
apply/regularity_holder_jet_class_succ; split.
  exact: norm_class_lower hh.
move=> i; apply: ih; first exact: regularity_class_partial.
move=> s hsz K hK hKU.
rewrite (holder_constant_agree (S := K)
  (g := (Dp U h (rcons s i) : T -> TW))).
  by apply: hs=> //; rewrite size_rcons hsz.
move=> x hx; apply: (@regularity_partial_rcons R m W C hC U h s i x).
  by rewrite hsz.
exact: hKU.
Qed.
End RegularityJetZero.
