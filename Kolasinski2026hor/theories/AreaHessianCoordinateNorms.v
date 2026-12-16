(** MK2, Lemma 7.6. Compare the norms of scalar Hessian
    entries and rows with the sum of absolute coordinate values. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerNormedTopology FiniteCoordinates EuclideanLebesgueHaar
  MeasureUP TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevGradientLength.
From Menne2013 Require Import InteriorCoordinateLpSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianCoordinateNorms.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation I := [the finType of (J * 'I_m)%type].
Local Notation e := (@coordinate_basis R m).
Variables (T : choiceType) (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Lemma mk2_7_6_hessian_coordinate_norms (h : 'I_m -> 'I_k -> 'I_m -> T -> R) :
  1 <= p -> (forall i j l, L (h i j l)) ->
  let d x := \sum_(z : I) `|h z.1.1 z.1.2 z.2 x| in
  L d /\
  (forall i j l, N (h i j l) <= N d) /\
  forall i j, let hrow x := NX ([ffun l => h i j l x] : X) in
    L hrow /\ N hrow <= N d.
Proof.
move=> hp hh d.
have [hD _] := @menne_3_6_interior_coordinate_abs_sum R T I mu hm p
  (fun z => h z.1.1 z.1.2 z.2) hp (fun z => hh z.1.1 z.1.2 z.2).
split; first exact hD.
have hD0 x : 0 <= d x by apply: sumr_ge0=> z _; exact: normr_ge0.
split.
- move=> i j l.
  apply: (@finite_total_scalar_lp_norm_order R T mu hm p%:E _ _ (hh i j l) hD)=> x.
  rewrite (ger0_norm (hD0 x)).
  rewrite /d (bigD1 ((i,j),l)) //= lerDl.
  by apply: sumr_ge0=> z _; exact: normr_ge0.
move=> i j hrow.
have hL : L hrow.
  apply: (@gt_sobolev_gradient_length_lp R T m mu hm p hp)=> l.
  have eH : (fun x : T => [ffun q => h i j q x] l) = h i j l.
    by apply: funext=> x; rewrite ffunE.
  by rewrite eH.
split; first exact hL.
apply: (@finite_total_scalar_lp_norm_order R T mu hm p%:E _ _ hL hD)=> x.
rewrite (ger0_norm (hD0 x)) (ger0_norm (inner_norm_nonnegative hX _)).
rewrite /hrow -(@inner_norm_topologyE R X _ hX).
apply: le_trans (EuclideanLebesgueHaar.euclidean_norm_coordinate_sum _) _.
have eD : d x=\sum_(z : J) \sum_(l < m) `|h z.1 z.2 l x| by rewrite /d pair_bigA.
rewrite eD (bigD1 (i,j)) //=.
have h0 : 0 <= \sum_(z : J | z != (i,j)) \sum_(l < m) `|h z.1 z.2 l x|.
  by apply: sumr_ge0=> z _; apply: sumr_ge0=> l _; exact: normr_ge0.
have he : (\sum_(l < m) `|h i j l x|) <=
    (\sum_(l < m) `|h i j l x|) + \sum_(z : J | z != (i,j)) \sum_(l < m) `|h z.1 z.2 l x| by rewrite lerDl.
apply: le_trans _ he.
by apply: ler_sum=> l _; rewrite ffunE.
Qed.
End HessianCoordinateNorms.
