(** MK2, Lemma 5.3. Apply the squared-distance argument to a
    class-two extension of the graph map on its closed convex base. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerBoundedness InnerConvex InnerNearestUP HilbertFormCompactness
  RealNormUP EuclideanHomOperator OrthogonalMaps AdjointUP RelativeClassUP EuclideanRelativeExtension MetricDiameter.
From Federer1959 Require Import ReachDefinition.
From MK2 Require Import ReachClosedGraphJets ReachDerivativeFields.
From MK2 Require Import ConvexGraphUniqueness ConvexGraphReach.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexGraphLemma.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R k).
Local Notation J := (Hom Y Z).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_inner_product R k).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hQ := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hQ).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation hNZ := (inner_norm_real_norm hQ).
Local Notation OJ := (@euclidean_operator_norm R m k).
Local Notation hOJ := (@euclidean_operator_norm_is_norm R m k).
Local Notation XM := (inner_metric_space hP).
Local Notation YM := (inner_metric_space hB).

Theorem mk2_5_3_convex_reach (C : set Y) (v : Y -> Z)
    (p : Hom X Y) (q : Hom X Z) (j : Hom Y X) (e : Hom Z X) (Delta : R) :
  is_orthogonal_map B P (hom_as_linear j) -> is_orthogonal_map Q P (hom_as_linear e) ->
  is_adjoint B P (hom_as_linear j) (hom_as_linear p) ->
  is_adjoint Q P (hom_as_linear e) (hom_as_linear q) ->
  (forall z, q z = 0 <-> range j z) -> is_inner_convex C -> @closed YM C -> 0<Delta ->
  @norm_class_relative R Y Z NY NZ hNY hNZ C C v 2%N ->
  (forall x D K, C x -> mk2_closed_graph_jet C v x D K ->
    forall u w, NZ (K u w)<=Delta*(NY u*NY w)) ->
  let W z := j z+e (v z) in let M := W @` C in
  (forall y, (forall z, C z -> Delta*NZ (q y-v z)<1) ->
    let F z := N (y-W z)^+2 in
    (forall x z, C x -> C z -> x!=z -> forall t, 0<t<1 ->
      F ((1-t)*:x+t*:z)<(1-t)*F x+t*F z) /\
    (forall a b, is_inner_nearest hP y M a -> is_inner_nearest hP y M b -> a = b)) /\
  (forall gamma, @inner_bounded R Y B hB C -> 0<=gamma ->
    (forall x z, C x -> C z -> NZ (v x-v z)<=gamma*NY (x-z)) ->
    let d := fine (@extended_metric_diameter R YM C) in
    @compact XM M /\ ((Delta^-1-gamma*d)%:E<=federer1959_reach M)%E).
Proof.
move=> hj he hPj hQe hKer hCv hClosed hDelta hRel hBound W M.
have [U [g [hC2 [hSub hV]]]] := (@euclidean_relative_class_extension R m Z NZ hNZ C C v 2%N).1 hRel.
have hEq x (hx : C x) : v x = g x := (hV x hx).2.
have [D [hDClass hD]] := @mk2_graph_operator_derivative_field R m k U g 1%N hC2.
have [K [hK hKClass]] := @mk2_class_directional_fields R Y J NY OJ hNY hOJ U D 0%N hDClass.
have hExt : mk2_closed_graph_extension C U v g D K.
  have hAgree x (hx : C x) (_ : U x) : v x = g x := hEq x hx.
  exact (conj hC2 (conj hDClass (conj hAgree (conj hD (conj hK hKClass))))).
have hJet x (hx : C x) : mk2_closed_graph_jet C v x (D x) (K x).
  exists U,g,D,K; split; first exact: hSub x hx.
  exact (conj hExt (conj erefl erefl)).
have hPoint x (hx : C x) u w : NZ (K x u w)<=Delta*(NY u*NY w).
  exact: (hBound x (D x) (K x) hx (hJet x hx) u w).
pose W' x := j x+e (g x).
have hWE x (hx : C x) : W x = W' x by rewrite /W /W' hEq.
have hImage : M = W' @` C.
  apply/seteqP; split=> z.
  - move=> [x hx <-]; exists x=> //; by rewrite hWE.
  - move=> [x hx <-]; exists x=> //; by rewrite hWE.
split.
- move=> y hClose F.
  have hClose' x (hx : C x) : Delta*NZ (q y-g x)<1 by rewrite -hEq //; exact: hClose.
  have [hStrict hUnique] := @mk2_5_3_convex_graph_unique R n m k C U g D K p q j e Delta
    hj he hPj hQe hKer hCv hSub hDelta (fun x hx=>hD x (hSub x hx))
    (fun x hx=>hK x (hSub x hx)) hPoint y hClose'.
  split; last by rewrite hImage.
  move=> x z hx hz hXZ t ht.
  have hc := hCv x z hx hz t (ltW (andP ht).1) (ltW (andP ht).2).
  rewrite /F (hWE _ hx) (hWE _ hz) (hWE _ hc).
  exact: hStrict x z hx hz hXZ t ht.
- move=> gamma hBd hGamma hLip d.
  have hLip' x z (hx : C x) (hz : C z) : NZ (g x-g z)<=gamma*NY (x-z).
    by rewrite -hEq // -hEq //; exact: hLip.
  rewrite hImage.
  exact: (@mk2_5_3_compact_convex_graph_reach R n m k C U g D K p q j e Delta gamma
    hj he hPj hQe hKer hCv hSub hDelta (fun x hx=>hD x (hSub x hx))
    (fun x hx=>hK x (hSub x hx)) hPoint hClosed hBd hGamma hLip').
Qed.
End ConvexGraphLemma.
