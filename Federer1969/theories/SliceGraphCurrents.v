(** Federer (1969), 4.3.7, p. 443: "Assuming T in F_m(U) with m >= n
    we infer from 4.3.2 (7) that
      G#(T restricted F^# phi) = (G#T) restricted q^# phi,
      T restricted F^# phi = p#[(G#T) restricted q^# phi]
    for every bounded Baire form phi of degree n on R^n, and that
      G#<T,F,y> = <G#T,q,y>,   <T,F,y> = p#<G#T,q,y>
    for L^n almost all y."

    Setting: SliceGraphMaps.v (U x R^n = slice_graph_domain in
    R^(N+n), G = slice_graph_map, p, q the block projections);
    T in F_(k+n)(U), so m = k + n >= n.  The pushes are the flat images
    of 4.1.14 (CurrentFlatLipschitzPushforward).

    Proof as printed: 4.3.2 (7) with V = U x R^n and H = q, because
    q o G = F; the second and fourth relations follow by applying p#,
    since p#G# = (p o G)# = 1_U# (4.1.14).
    Proof details supplied: the hypotheses of the library form of
    4.3.2 (7) are derived, not assumed: G#T is flat (4.1.14), and
    T restricted F^# phi is flat (4.3.1, federer_4_3_1_flat); the flatness
    of (G#T) restricted q^# phi follows from the first relation, that of
    <G#T,q,y> from the third.  Slices and contractions depend only on
    the map, not on its Lipschitz witness, so F may replace q o G.
    The flatness of the slices is part of the a.e. conclusions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms LipschitzUP
  MetricLocalLipschitzComposition SmoothCompactSet CurrentSpaces
  FlatCurrentsUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions EuclideanBlockLinearMaps
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzComposition CurrentFlatIdentityPushforward
  MapSliceDefinition MapSliceCurrent MapSliceContinuity MapSliceTopAction
  SlicePropertiesImageContraction SlicePropertiesImageSlice SliceGraphMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceGraphCurrents.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation ZT:=(real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R (N+n)))).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation A:=(A_m (R_n R n) R^o n).
Local Notation V:=(@slice_graph_domain R N n U).
Local Notation hV:=(@slice_graph_domain_open R N n U hU).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation hGI:=(@slice_graph_image R N n U F).
Local Notation hGL:=(@slice_graph_lipschitz R N n U hU F hF).
Local Notation p:=(@euclidean_first_block R N n).
Local Notation hPI:=(@slice_graph_first_image R N n U).
Local Notation hPL:=(@slice_graph_first_lipschitz R N n U hU).
Local Notation q:=(@euclidean_last_block R N n).
Local Notation hQL:=(@slice_graph_last_lipschitz R N n U hU).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CV d:=(@current_space R h2 (N+n) V hV d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation flatV d:=(@is_flat_current R h2 (N+n) d V hV).
Local Notation PushG d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N (N+n) d U V hU hV G hGI hGL T hT).
Local Notation PushP d S hS:=(@CurrentFlatLipschitzPushforward.value
  R h2 (N+n) N d V U hV hU p hPI hPL S hS).
Local Notation SF T hT phi:=(@map_slice_form_contraction R h2 N n k U hU F
  hF T hT phi).
Local Notation SQ S hS phi:=(@map_slice_form_contraction R h2 (N+n) n k V
  hV q hQL S hS phi).
Local Notation sliceF T hT y:=(@map_slice R h2 N n k U hU F hF T hT y).
Local Notation sliceQ S hS y:=(@map_slice R h2 (N+n) n k V hV q hQL S hS y).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).

(** Source for [slice_graph_push_flat]: G#T is a flat chain in
    U x R^n, Federer 4.1.14, p. 371, used for G#T in 4.3.7, p. 443.
    Supporting lemma (hypothesis of 4.3.2 (7) derived). *)
Lemma slice_graph_push_flat d (S:C d) (hS:flat d S):flatV d (PushG d S hS).
Proof.
exact:(proj1 (@CurrentFlatLipschitzPushforward.laws R h2 N (N+n) d U V hU hV
  G hGI hGL S hS)).
Qed.

(** Source for [slice_graph_identity_value]: 1_U#T = T, Federer
    4.1.14, p. 371, for any map equal to the identity, as p o G in
    4.3.7, p. 443.  Supporting lemma. *)
Lemma slice_graph_identity_value d (f:X->X) (e:f=fun x=>x)
    (hI:forall x,U x->U (f x))
    (hL:@is_locally_metric_lipschitz R XT XT U f) (S:C d) (hS:flat d S):
  @CurrentFlatLipschitzPushforward.value R h2 N N d U U hU hU f hI hL S hS=S.
Proof. by subst f;exact:current_flat_lipschitz_identity_pushforward. Qed.

(** Source for [slice_graph_section_push]: p#(G#S) = (p o G)#S = S,
    since p o G = 1_U, Federer 4.3.7, p. 443, with 4.1.14, p. 371.
    Supporting lemma for the second and fourth relations. *)
Lemma slice_graph_section_push d (S:C d) (hS:flat d S)
    (hW:flatV d (PushG d S hS)):PushP d (PushG d S hS) hW=S.
Proof.
have hc:=@current_flat_lipschitz_pushforward_composition R h2 N (N+n) N d
  U V U hU hV hU G p hGI hPI hGL hPL S hS.
rewrite (slice_graph_identity_value
  (funext (@slice_graph_first R N n F))) in hc.
rewrite [RHS]hc.
exact:current_flat_lipschitz_pushforward_proof_independent.
Qed.

(** Source for [slice_graph_contraction_flat]: T restricted F^# phi is
    flat, Federer 4.3.1, p. 437 (federer_4_3_1_flat), used in 4.3.7,
    p. 443.  Supporting lemma (hypothesis of 4.3.2 (7) derived). *)
Lemma slice_graph_contraction_flat (T:C (k+n)) (hT:flat (k+n) T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->flat k (SF T hT phi).
Proof.
move=>hPhi;have[K hTK]:=hT;exists K.
exact:(@federer_4_3_1_flat R h2 N n U hU F hF k K T hT phi hPhi hTK).
Qed.

(** Source for [federer_4_3_7_contraction]: "G#(T restricted F^# phi)
    = (G#T) restricted q^# phi for every bounded Baire form phi of
    degree n on R^n", Federer 4.3.7, p. 443, from 4.3.2 (7), p. 438.
    Direct formalisation (T in F_m(U), m = k + n). *)
Theorem federer_4_3_7_contraction (T:C (k+n)) (hT:flat (k+n) T)
    (phi:Y->A) (hPhi:is_map_slice_bounded_baire_form h2 phi):
  PushG k (SF T hT phi) (slice_graph_contraction_flat hT hPhi)=
    SQ (PushG (k+n) T hT) (slice_graph_push_flat hT) phi.
Proof.
pose fl:=@metric_local_lipschitz_composition R XT ZT YT U V G q hGI hGL hQL.
have e:SF T hT phi=@map_slice_form_contraction R h2 N n k U hU
    (fun x=>q (G x)) fl T hT phi.
  exact:(slice_contraction_map_congr (esym
    (funext (@slice_graph_last R N n F)))).
have hS:=eq_ind _ (flat k) (slice_graph_contraction_flat hT hPhi) _ e.
apply:(eq_trans (@current_flat_lipschitz_pushforward_congruence R h2 N (N+n)
  k U V hU hV G hGI hGL _ _ (slice_graph_contraction_flat hT hPhi) hS e)).
exact:(@federer_4_3_2_7_contraction R h2 N (N+n) k U hU V hV G hGI hGL n q
  hQL T hT phi hS (slice_graph_push_flat hT) hPhi).
Qed.

(** Source for [slice_graph_image_contraction_flat]: (G#T) restricted
    q^# phi is flat, being G#(T restricted F^# phi) (first relation of
    Federer 4.3.7, p. 443, and 4.1.14).  Supporting lemma. *)
Lemma slice_graph_image_contraction_flat (T:C (k+n)) (hT:flat (k+n) T)
    (phi:Y->A) (hPhi:is_map_slice_bounded_baire_form h2 phi):
  flatV k (SQ (PushG (k+n) T hT) (slice_graph_push_flat hT) phi).
Proof.
exact:(eq_ind _ (flatV k)
  (slice_graph_push_flat (slice_graph_contraction_flat hT hPhi)) _
  (federer_4_3_7_contraction hT hPhi)).
Qed.

(** Source for [federer_4_3_7_contraction_projection]: "T restricted
    F^# phi = p#[(G#T) restricted q^# phi]", Federer 4.3.7, p. 443.
    Direct formalisation; proof: apply p# to federer_4_3_7_contraction
    and use p#G# = (p o G)# = 1_U# (4.1.14, p. 371). *)
Theorem federer_4_3_7_contraction_projection (T:C (k+n))
    (hT:flat (k+n) T) (phi:Y->A)
    (hPhi:is_map_slice_bounded_baire_form h2 phi):
  SF T hT phi=PushP k (SQ (PushG (k+n) T hT) (slice_graph_push_flat hT) phi)
    (slice_graph_image_contraction_flat hT hPhi).
Proof.
apply:(eq_trans (esym (slice_graph_section_push
  (slice_graph_push_flat (slice_graph_contraction_flat hT hPhi))))).
exact:(@current_flat_lipschitz_pushforward_congruence R h2 (N+n) N k V U hV
  hU p hPI hPL _ _ _ _ (federer_4_3_7_contraction hT hPhi)).
Qed.

(** Source for [slice_graph_map_slice_congr]: <T,f,y> depends only on
    the map f, Federer 4.3.1, p. 437 (the Lipschitz witness is
    irrelevant); used with f = q o G = F in 4.3.7, p. 443.  Supporting
    lemma. *)
Lemma slice_graph_map_slice_congr (f1 f2:X->Y)
    (h1:@is_locally_metric_lipschitz R XT YT U f1)
    (h2':@is_locally_metric_lipschitz R XT YT U f2) (T:C (k+n))
    (hT:flat (k+n) T) y:
  f1=f2->@map_slice R h2 N n k U hU f1 h1 T hT y=
    @map_slice R h2 N n k U hU f2 h2' T hT y.
Proof. by move=>e;subst f2;rewrite (Prop_irrelevance h1 h2'). Qed.

(** Source for [slice_graph_flat_transfer]: transport of "Z is flat and
    G#Z = W" along Z' = Z, supporting the third relation of Federer
    4.3.7, p. 443.  Abstract supporting lemma. *)
Lemma slice_graph_flat_transfer d (Z1 Z2:C d) (W:CV d):Z1=Z2->
  (exists hZ:flat d Z2,PushG d Z2 hZ=W)->exists hZ:flat d Z1,PushG d Z1 hZ=W.
Proof. by move=>->. Qed.

(** Source for [slice_graph_section_transfer]: from G#Z = W follows
    Z = p#W, by p#G# = 1_U# (Federer 4.3.7, p. 443; 4.1.14, p. 371).
    Abstract supporting lemma for the fourth relation. *)
Lemma slice_graph_section_transfer d (Z:C d) (W:CV d):
  (exists hZ:flat d Z,PushG d Z hZ=W)->exists hW:flatV d W,Z=PushP d W hW.
Proof.
case=>hZ<-;exists (slice_graph_push_flat hZ).
by rewrite slice_graph_section_push.
Qed.

(** Source for [federer_4_3_7_slice]: "G#<T,F,y> = <G#T,q,y> for L^n
    almost all y", Federer 4.3.7, p. 443, from 4.3.2 (7), p. 438.
    Direct formalisation; the flatness of <T,F,y> (needed for G#) is
    part of the conclusion, as in federer_4_3_2_7_slice. *)
Theorem federer_4_3_7_slice (T:C (k+n)) (hT:flat (k+n) T):
  measure_almost_everywhere Leb [set y|exists hZ:flat k (sliceF T hT y),
    PushG k (sliceF T hT y) hZ=sliceQ (PushG (k+n) T hT)
      (slice_graph_push_flat hT) y].
Proof.
have[K hTK]:=hT.
pose fl:=@metric_local_lipschitz_composition R XT ZT YT U V G q hGI hGL hQL.
apply:(measure_almost_everywhere_mono hLeb _ (@federer_4_3_2_7_slice R h2 N
  (N+n) n k U hU V hV G hGI hGL q hQL K T hTK hT (slice_graph_push_flat hT))).
move=>y hy.
exact:(slice_graph_flat_transfer (slice_graph_map_slice_congr hF fl hT y
  (esym (funext (@slice_graph_last R N n F)))) hy).
Qed.

(** Source for [federer_4_3_7_slice_projection]: "<T,F,y> =
    p#<G#T,q,y> for L^n almost all y", Federer 4.3.7, p. 443.  Direct
    formalisation; proof: apply p# to federer_4_3_7_slice, p#G# = 1_U#.
    The flatness of <G#T,q,y> is part of the conclusion. *)
Theorem federer_4_3_7_slice_projection (T:C (k+n)) (hT:flat (k+n) T):
  measure_almost_everywhere Leb [set y|exists hW:flatV k (sliceQ
    (PushG (k+n) T hT) (slice_graph_push_flat hT) y),
    sliceF T hT y=PushP k (sliceQ (PushG (k+n) T hT)
      (slice_graph_push_flat hT) y) hW].
Proof.
apply:(measure_almost_everywhere_mono hLeb _ (federer_4_3_7_slice hT)).
by move=>y;exact:slice_graph_section_transfer.
Qed.

End SliceGraphCurrents.
