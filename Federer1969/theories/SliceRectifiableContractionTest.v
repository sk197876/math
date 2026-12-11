(** Federer (1969), 4.3.8 (1), p. 444, for test forms phi in D^n(R^n):
      (H^m ^ xi) restricted F^# phi = H^m ^ (xi restricted <phi o f,
      /\^n ap Df>),
    with m = k + n, by the computation printed in the proof:
      [(H^m ^ xi) restricted F^# phi](psi)
        = (p#[G#(H^m ^ xi) restricted q^# phi])(psi)          (4.3.7)
        = G#(H^m ^ xi)[q^# phi ^ p^# psi]
        = int_W <[/\_m ap Dg] xi, [q^# phi ^ p^# psi] o g> dH^m (4.1.30)
        = int_W <xi, [/\^n ap Df](phi o f) ^ psi> dH^m.
    Here <phi o f, /\^n ap Df>(x) = (/\^n ap Df(x))^* phi(f(x)) is
    A_m_dual (ap Df(x)) (phi (F x)), xi restricted alpha is left_interior
    (1.5.1, p. 21), and the degree (k+n)-n of the contraction is
    identified with k (exterior_reindex (addnK n k)).
    Proof details supplied: G#(H^m ^ xi) restricted q^# phi is the
    classical contraction by the smooth form q^# phi
    (federer_4_3_1_smooth_contraction, q linear); its support lies in
    G(spt(H^m ^ xi)), contained in G(K) (federer_4_3_1_support,
    current_flat_lipschitz_pushforward_support,
    current_rectifiable_source_support); p# is evaluated by
    slice_rectifiable_projection_action; at points x of K the test form
    q^# phi ^ chi takes at G(x) the value q^* phi(F x) ^ p^* psi(x)
    (q o G = F, p o G = 1_U), and outside K the field xi vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormOpenDomainLaws NormDifferentialLinear InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure MeasureUP MeasureIntegralUP
  ExteriorGrading ExteriorHomogeneousProducts AlternatingForms
  AlternatingDual AlternatingPairing AlternatingProduct ExteriorMaps
  LeftInterior ScalarCoefficients LipschitzUP
  SmoothCompactSet SmoothTestSpaces SmoothFormPullbackUP
  SmoothFormPullbackSealed SummableRealFunctionUP CurrentSpaces
  FlatCurrentsUP CurrentTestFormProduct CurrentContraction
  CurrentDegreeTransport CurrentCartesianZeroSwapSlice
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableSourceSupport
  EuclideanBlockLinearMaps MapSliceTopAction MapSliceCurrent
  MapSliceSmoothContraction MapSliceSupport SliceGraphMaps
  SliceGraphCurrents SliceRectifiableAlgebra SliceRectifiableDifferential
  SliceRectifiableGraphAction SliceRectifiableProjectionAction
  SliceRectifiableTestBaire.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rectifiable_interior_reindex]: "<[/\_m ap Dg] xi,
    q^# phi ^ p^# psi> = <xi, [/\^n ap Df](phi o f) ^ psi>" with
    "q o ap Dg(x) = ap Df(x) and p o ap Dg(x) = 1", Federer 4.3.8,
    p. 444, and 1.5.1, p. 21, in the degrees m = k + n of the slice:
    the contraction xi restricted L^* a has degree (k+n)-n = k.
    Supporting lemma (slice_rectifiable_graph_pairing with the degree
    identifications). *)
Lemma slice_rectifiable_interior_reindex (K:fieldType)
    (h2:(1+1:K)!=0) (X Y Z:lmodType K) (L:{linear X->Y})
    (E:{linear X->Z}) (p:{linear Z->X}) (q:{linear Z->Y}) k n
    (e:(n+k=k+n)%N) (xi:exterior_power X (k+n)) (a:A_m Y K^o n)
    (b:A_m X K^o k):
  (forall v,q (E v)=L v)->(forall v,p (E v)=v)->
  pairing (exterior_power_map E (k+n) xi) (form_reindex e
    (form_wedge h2 (scalar_bilinear K) (A_m_dual q a) (A_m_dual p b)))=
  pairing (exterior_reindex (addnK n k)
    (left_interior h2 (leq_addl k n) xi (A_m_dual L a))) b.
Proof.
move=>hq hp.
rewrite current_pairing_degree_reindex.
rewrite -(@slice_rectifiable_graph_pairing K h2 X Y Z L E p q n (k+n)
  (leq_addl k n) xi a _ hq hp).
congr (pairing _ _).
move:(esym (addnK n k)) (subnKC (leq_addl k n)).
case:(k+n-n)%N/ =>e1.
by rewrite (eq_irrelevance e1 e).
Qed.

Section SliceRectifiableContractionTest.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ:=(inner_norm_real_norm
  (@euclidean_inner_productP R (N+n))).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation A:=(A_m Y R^o n).
Local Notation DY:=(@current_test_space R h2 n FullY hFullY n).
Local Notation tY phi:=(@current_test_value R h2 n FullY hFullY n phi).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation V:=(@slice_graph_domain R N n U).
Local Notation hV:=(@slice_graph_domain_open R N n U hU).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation hGI:=(@slice_graph_image R N n U F).
Local Notation hGL:=(@slice_graph_lipschitz R N n U hU F hF).
Local Notation q:=(@euclidean_last_block R N n).
Local Notation hQL:=(@slice_graph_last_lipschitz R N n U hU).
Local Notation hq:=(@federer_4_3_7_last_class_infinity R N n U hU).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation SF phi:=(@map_slice_form_contraction R h2 N n k U hU F hF
  T hTF phi).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).
Local Notation E x:=(hom_as_linear (slice_rectifiable_graph_hom
  (slice_rectifiable_differential xi F x))).

(** Source for [slice_rectifiable_contraction_field]: "xi restricted
    <phi o f, /\^n ap Df>", Federer 4.3.8 (1), p. 444: the (m-n)-vector
    field x |-> xi(x) restricted (/\^n ap Df(x))^* phi(f(x)), with the
    degree (k+n)-n identified with k.  Definition. *)
Definition slice_rectifiable_contraction_field (phi:Y->A) (x:X):
    exterior_power X k:=
  exterior_reindex (addnK n k) (left_interior h2 (leq_addl k n) (xi x)
    (A_m_dual (Df x) (phi (F x)))).
Local Notation eta:=slice_rectifiable_contraction_field.

(** Source for [slice_rectifiable_contraction_support]: spt((G#(H^m ^
    xi)) restricted q^# phi) is contained in G(K), Federer 4.3.1,
    p. 435 ("spt(T restricted f^# phi) c spt T"), 4.1.14, p. 371, and
    4.1.30, p. 387 (spt xi in K).  Supporting lemma. *)
Lemma slice_rectifiable_contraction_support (phi:Y->A)
    (hPhi:is_map_slice_bounded_baire_form h2 phi):
  @current_support R h2 (N+n) V hV k
    (@map_slice_form_contraction R h2 (N+n) n k V hV q hQL
      (@CurrentFlatLipschitzPushforward.value R h2 N (N+n) (k+n) U V hU hV
        G hGI hGL T hTF) (slice_graph_push_flat hF hTF) phi)
  `<=` G @` smooth_compact_carrier K.
Proof.
move=>z hz.
have hz':=(@federer_4_3_1_support R h2 (N+n) n k V hV q hQL _
  (slice_graph_push_flat hF hTF) phi hPhi z hz).2.
have[x hx <-]:=@current_flat_lipschitz_pushforward_support R h2 N (N+n)
  (k+n) U V hU hV G hGI hGL T hTF z hz'.
by exists x;first exact:(current_rectifiable_source_support hXi hT hx).
Qed.

(** Source for [slice_rectifiable_contraction_test]: "[(H^m ^ xi)
    restricted F^# phi](psi) = ... = int_W <xi, [/\^n ap Df](phi o f)
    ^ psi> dH^m", Federer 4.3.8, p. 444, proof of (1), for phi in
    D^n(R^n) and psi in D^(m-n)(U).  Supporting lemma. *)
Lemma slice_rectifiable_contraction_test (phi:DY)
    (hPhi:is_map_slice_bounded_baire_form h2 (tY phi)) (psi:DT k):
  is_measure_integral Hm (real_total_integrand (fun x=>
    pairing (eta (tY phi) x) (tX k psi x)))
    (@current_value R h2 N U hU k (SF (tY phi)) psi)%:E.
Proof.
rewrite (@federer_4_3_7_contraction_projection R h2 N n k U hU F hF T hTF
  _ hPhi).
have[chi [-> hChi]]:=@slice_rectifiable_projection_action R h2 N n k U hU
  F hF K _ (slice_graph_image_contraction_flat hF hTF hPhi) psi
  (slice_rectifiable_contraction_support hPhi).
rewrite (@federer_4_3_1_smooth_contraction R h2 (N+n) n k V hV q hQL hq).
rewrite current_contraction_evaluation current_degree_transport_evaluation.
set omega:=(current_test_degree_transport h2 hV _ _).
have hA:=@slice_rectifiable_graph_action R h2 N n (k+n) U hU K xi hXi T hT
  F hF omega.
suff->:(fun x=>pairing (eta (tY phi) x) (tX k psi x))=
  (fun x=>pairing (exterior_power_map (E x) (k+n) (xi x))
    (@current_test_value R h2 (N+n) V hV (k+n) omega (G x))) by [].
apply:funext=>x.
have[hx|hx]:=eqVneq (xi x) 0.
  rewrite /eta hx linear0 current_pairing_degree_reindex.
  by rewrite left_interior_characteristic /pairing !linear0.
have hK:smooth_compact_carrier K x.
  apply:contrapT=>hK;case/eqP:hx.
  exact:(current_rectifiable_field_outside hXi hK).
have hUx:U x:=smooth_compact_in_domain K x hK.
have hGV:=@slice_graph_image R N n U F x hUx.
rewrite current_test_degree_transport_values current_test_form_product_values;
  last exact:hGV.
rewrite (smooth_form_pullback_values
  (@SmoothFormPullback.laws R h2 (N+n) n n V FullY hV hFullY q
    (fun _ _=>Logic.I) hq) _ hGV
  (norm_differential_linear hNZ hNY (hV hGV)
    (@slice_graph_last_bounded R N n))).
rewrite (hChi x hK) (@slice_graph_last R N n F).
apply:esym;apply:slice_rectifiable_interior_reindex=>v.
  transitivity (@euclidean_last_block R N n (slice_rectifiable_graph_hom
    (slice_rectifiable_differential xi F x) v));first by [].
  by rewrite slice_rectifiable_graph_homE slice_graph_last.
transitivity (@euclidean_first_block R N n (slice_rectifiable_graph_hom
  (slice_rectifiable_differential xi F x) v));first by [].
by rewrite slice_rectifiable_graph_homE slice_graph_first.
Qed.

(** Source for [federer_4_3_8_1_test_form]: "(H^m ^ xi) restricted
    F^# phi = H^m ^ (xi restricted <phi o f, /\^n ap Df>)", Federer
    4.3.8 (1), p. 444, for phi in D^n(R^n): the right side is the
    current psi |-> int <xi restricted <phi o f, /\^n ap Df>, psi>
    dH^m of degree m - n = k (4.1.7, p. 355; the field is
    slice_rectifiable_contraction_field), stated by its integral
    action on every psi in D^k(U).  Direct formalisation for test
    forms. *)
Theorem federer_4_3_8_1_test_form (phi:DY) (psi:DT k):
  is_measure_integral Hm (real_total_integrand (fun x=>
    pairing (eta (tY phi) x) (tX k psi x)))
    (@current_value R h2 N U hU k (SF (tY phi)) psi)%:E.
Proof.
apply:slice_rectifiable_contraction_test.
exact:slice_rectifiable_test_form_baire.
Qed.
End SliceRectifiableContractionTest.
