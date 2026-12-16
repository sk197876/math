(** Menne (2010), proof of Lemma 3.15(5), pp. 395–396.
    The support of the limiting Q-point gives a finite fibre.
    Matching each atom to an atom of a nearby Q-point gives
    both approximations to this fibre in the ambient distance. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities InnerProductUP InnerProductLaws Hom Bilinear
  CompleteMetricUP EuclideanClosedBallCompact MetricDensities.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric SheetSeparation
  MatchingCompleteness LipschitzGraphCompletion ApproximationStatement.
From Menne2012 Require Import Lemma57Statement ProjectionPairGeometry
  Approximation315Function Approximation315Graph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LimitFibre.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Xn := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GA := (projection_grassmann R (n+m) n).
Variables (T : GA) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.

(** Source for [projection_pair_section]: Menne (2010),
    3.14 and the proof of 3.15(5), pp. 389, 395. The point with
    coordinates (y,v) is π* y + σ* v. *)
Local Lemma projection_pair_section :
  exists join : Xn -> Xm -> X,
    forall y v, pi (join y v) = y /\ sigma (join y v) = v.
Proof.
have [pis [sigmas [[pis_orth pis_adj] [sigmas_orth sigmas_adj] T_range pi_sigmas]]] := projections.
have pi_pis y : pi (pis y) = y.
  apply/eqP; rewrite -subr_eq0; apply/eqP.
  have inner_space := @euclidean_inner_productP R n.
  apply: (inner_left_separates inner_space)=> u.
  rewrite (bilBl (inner_bilinear inner_space)) euclidean_inner_symmetric.
  by rewrite (pis_adj u (pis y)) (pis_orth u y) euclidean_inner_symmetric subrr.
have sigma_sigmas v : sigma (sigmas v) = v.
  apply/eqP; rewrite -subr_eq0; apply/eqP.
  have inner_space := @euclidean_inner_productP R m.
  apply: (inner_left_separates inner_space)=> w.
  rewrite (bilBl (inner_bilinear inner_space)) euclidean_inner_symmetric.
  by rewrite (sigmas_adj w (sigmas v)) (sigmas_orth w v) euclidean_inner_symmetric subrr.
have sigma_pis y : sigma (pis y) = 0.
  apply: (inner_left_separates (@euclidean_inner_productP R m))=> w.
  rewrite euclidean_inner_symmetric (sigmas_adj w (pis y)) euclidean_inner_symmetric.
  rewrite -(pis_adj y (sigmas w)) /= pi_sigmas.
  exact: (bil0r (inner_bilinear (@euclidean_inner_productP R n)) y).
exists (fun (y : Xn) (v : Xm) => (pis y + sigmas v)%R)=> y v; split.
- by rewrite [pi _]linearD /= pi_pis pi_sigmas addr0.
- by rewrite [sigma _]linearD /= sigma_pis sigma_sigmas add0r.
Qed.

Local Lemma coordinate_distance_bound (x z : X) :
  mdist x z <= mdist (pi x : Xn) (pi z) + mdist (sigma x : Xm) (sigma z).
Proof.
rewrite !inner_metric_distanceE.
have h := menne_projection_norm_split projections (x-z).
by rewrite [pi (x-z)]linearB [sigma (x-z)]linearB /= in h.
Qed.

Variables (mu : set X -> \bar R) (A : set X) (Q : nat) (a : X) (r L : R).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).
Local Notation Xs y := (menne_3_15_positive_fibre mu pi A y).
Local Notation positive := [set x : X | A x /\ (0 < upper_metric_density n mu x)%E].
Local Notation M := (menne_multiple_point_space Xm Q).

Local Lemma full_fibre_atoms (y : Xn) (v : Xm) :
  Y y -> menne_qpoint_support (f y) v ->
  exists2 x, Xs y x & sigma x = v.
Proof.
move=> Yy hy.
have [x [Ax px] sx] := menne_3_15_f_support Yy hy.
have at_x : menne2012_fibre pi A y x by split.
have [upper_x _] := menne_3_15_Y_theta Yy at_x.
have positive_x : (0 < upper_metric_density n mu x)%E.
  rewrite upper_x lte_fin ltr0n -(menne_3_15_f_at projections Yy at_x) sx.
  exact: hy.
exists x=> //; exact: conj at_x positive_x.
Qed.

Local Lemma positive_fibre_atom (y : Xn) (x : X) :
  Y y -> Xs y x -> menne_qpoint_support (f y) (sigma x).
Proof.
move=> Yy [at_x positive_x].
rewrite /menne_qpoint_support /= (menne_3_15_f_at projections Yy at_x).
by move: positive_x; rewrite (menne_3_15_Y_theta Yy at_x).1 lte_fin ltr0n.
Qed.

(** Source for [menne_3_15_limit_fibre]: Menne (2010), proof of
    Lemma 3.15(5), pp. 395–396. The support at a point of the
    closed multivalued graph gives the limiting centres. *)
Theorem menne_3_15_limit_fibre (y : Xn) :
  0 <= L -> closure Y y -> closure positive `<=` A ->
  (forall z w : Xn, Y z -> Y w ->
    menne_matching_distance (f z) (f w) <= L * mdist z w) ->
  exists (I : finType) (x : I -> X),
    injective x /\
    (forall i, A (x i) /\ pi (x i) = y) /\
    forall e, 0 < e -> exists w, Y w /\ forall z, Xs w z -> exists i, mdist (x i) z < e.
Proof.
move=> L0 cl_y good_closed lip_f.
have complete_M := @menne_multiple_point_space_complete R Xm Q 0
  (@euclidean_closed_metric_ball_compact R m).
have [g [agrees [lip_g _]]] :=
  @menne_closed_lipschitz_graph R Xn M Y f L complete_M L0 lip_f.
have [join coordinates] := projection_pair_section.
have [u Hu] := menne_qpoint_tuple_exists (g y).
pose atoms := [fset tnth u i | i : 'I_Q]%fset.
pose I := [the finType of (fset_sub_type atoms : Type)].
pose x (i : I) := join y (val i).
have atomP v : menne_qpoint_support (g y) v <-> v \in atoms.
  rewrite -Hu; split.
  - move/menne_qpoint_supportE/tnthP=> [i ->].
    by apply/imfsetP; exists i; first rewrite inE.
  - move/imfsetP=> [i _ ->]; apply/menne_qpoint_supportE.
    exact: mem_tnth.
have choose_y e : 0 < e -> exists w : Xn, Y w /\ (1+L) * mdist y w < e.
  move=> e0.
  have denom_pos : 0 < 1+L by apply: lt_le_trans (ltr01 : 0 < (1 : R)) _; rewrite lerDl.
  have near : nbhs y (ball y (e/(1+L))) by apply: nbhsx_ballx; rewrite divr_gt0.
  have [w [Yw close]] := cl_y _ near.
  exists w; split=> //.
  have dyw : mdist y w < e/(1+L) by move: close; rewrite ballEmdist /=.
  by rewrite [in ltLHS]mulrC -ltr_pdivlMr.
have ambient_bound (i : I) (w : Xn) (z : X) :
    Y w -> pi z = w ->
    mdist (val i : Xm) (sigma z) <= menne_matching_distance (g y) (g w) ->
    mdist (x i) z <= (1+L) * mdist y w.
  move=> Yw pz height.
  apply: le_trans (coordinate_distance_bound (x i) z) _.
  rewrite /x (coordinates y (val i)).1 (coordinates y (val i)).2 pz mulrDl mul1r.
  exact: lerD (lexx _) (le_trans height (lip_g y w cl_y (subset_closure Yw))).
exists I, x; split.
- move=> i j equal; apply: val_inj.
  have same := congr1 (fun z => sigma z) equal.
  by rewrite /x !(coordinates y _).2 in same.
- split.
  + move=> i; split; last exact: (coordinates y (val i)).1.
    apply: good_closed=> W near.
    have [e e0 in_W] := (metricType_numDomainType.nbhs_mdistP (x i) W).1 near.
    have [w [Yw close]] := choose_y e e0.
    have atom_i : menne_qpoint_support (g y) (val i) by apply/atomP; exact: fsvalP.
    have [w' atom_w' match_w'] := menne_qpoint_support_match (g w) atom_i.
    have at_f : menne_qpoint_support (f w) w' by rewrite -(agrees w Yw).
    have [z [at_z pos_z] sz] := full_fibre_atoms Yw at_f.
    exists z; split; first exact: conj at_z.1 pos_z.
    apply: in_W.
    have bounded : mdist (x i) z <= (1+L) * mdist y w.
      apply: (@ambient_bound i w z Yw at_z.2).
      by rewrite sz metric_sym menne_matching_distance_sym.
    exact: le_lt_trans bounded close.
  + move=> e e0; have [w [Yw close]] := choose_y e e0.
    exists w; split=> // z Xz.
    have at_g : menne_qpoint_support (g w) (sigma z).
      by rewrite (agrees w Yw); exact: positive_fibre_atom Yw Xz.
    have [v Hv match_v] := menne_qpoint_support_match (g y) at_g.
    have mem_v := (atomP v).1 Hv.
    pose i := (@FSetSub _ atoms v mem_v : I).
    exists i.
    have bounded := @ambient_bound i w z Yw Xz.1.2 match_v.
    exact: le_lt_trans bounded close.
Qed.

End LimitFibre.
