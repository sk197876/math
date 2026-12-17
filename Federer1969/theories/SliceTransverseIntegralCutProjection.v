(** Federer (1969), 4.3.11, p. 448. For the original
    boundary, restrict the finitely many transverse
    strata to the compact weighted carrier. If the
    fibre has dimension zero, the transverse rank
    condition makes this boundary carrier empty. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanSubmanifoldUP TangentConeUP EuclideanLebesgueDimensions MeasureUP MeasureBasic
  RegularMeasureUP MetricDensities SliceTransverseCompactBoundary
  SliceTransverseBoundaryNull SliceTransverseProjectedFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryProjection.
Variable R : realType.
Variables N n k : nat.
Local Notation X a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation d := ((n+k).-1).
Variables (U : set (XT N)) (f : X N->X n) (D : X N->Hom (X N) (X n)).
Hypothesis hf : is_norm_class_one_field (NX N) (NX n) U f D.
Variable mu : set (IT N)->\bar R.
Hypotheses (hm : is_measure mu) (hr : is_regular_measure mu).
Variables (I : finType) (L : I->set (XT N)) (B O : set (XT N)) (b : R).
Hypotheses (hB : @compact (XT N) B) (hBU : B `<=` U) (hBO : B `<=` O)
  (hCover : B `<=` \bigcup_i L i)
  (hClosure : forall i, O `&` @closure (XT N) (L i) `<=` L i)
  (hRank : forall i x, B x -> L i x -> forall y : X n,
    exists v, norm_tangent_cone (NX N) (L i) x v /\ D x v=y)
  (hL : forall i,@is_euclidean_submanifold R N d 1%N (L i))
  (hb : 0<b) (hDensity : forall x, B x -> (@upper_metric_density R (IT N) d mu x<b%:E)%E).

(** Source for [slice_transverse_cut_boundary_projection]:
    the finite boundary strata in Federer 4.3.11,
    p. 448, using the submersion coordinates of
    3.1.22, pp. 235–236. *)
Theorem slice_transverse_cut_boundary_projection : (0<n)%N ->
  exists c : R, 0<=c /\
    forall A : set (IT n), measure_measurable Leb A -> (Leb A< +oo)%E ->
      (mu ((f @^-1` A) `&` B)<=c%:E*Leb A)%E.
Proof.
move=> hn.
case: k hL hDensity=> [|p] hLs hDens.
- have hNil : B=set0.
    apply/seteqP; split=> x; last by move=> [].
    move=> hx; have [i _ hi] := @hCover x hx.
    have hDim := @slice_transverse_tangent_rank_bound R N (n+0).-1 n (L i) x (D x)
      (hLs i) hi (@hRank i x hx hi).
    have hStrict : (n.-1<n)%N by rewrite -{2}(prednK hn) ltnSn.
    rewrite addn0 in hDim.
    by move: (leq_ltn_trans hDim hStrict); rewrite ltnn.
  exists 0; split; first exact: lexx.
  by move=> A _ _; rewrite hNil setI0 (measure_empty hm) mul0e.
pose S i := B `&` L i.
have hL' i : @is_euclidean_submanifold R N (n+p) 1%N (L i).
  by have h := hLs i; rewrite addnS in h.
have hC i : @compact (XT N) (S i).
  exact: (@slice_transverse_compact_boundary_piece R (XT N) B O (L i) hB hBO (@hClosure i)).
have hSC : B `<=` \bigcup_i S i.
  move=> x hx; have [i _ hi] := @hCover x hx; by exists i; split.
have hDS i x : S i x -> (@upper_metric_density R (IT N) (n+p) mu x<b%:E)%E.
  by move=> hx; have h := @hDens x hx.1; rewrite addnS in h.
exact: (@slice_transverse_projected_family R N n p U f D mu hf hm hr I L S B hL' hC
  (fun i x hx=>@hBU x hx.1) (fun i x hx=>hx.2) hSC
  (fun i x hx y=>@hRank i x hx.1 hx.2 y) b hb hDS).
Qed.
End BoundaryProjection.
