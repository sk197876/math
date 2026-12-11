(** Giusti (2003), Theorem 10.5, p. 354, and section 10.2.
    Repeated tangential differentiation of a constant homogeneous
    solution preserves the equation and the flat zero condition
    on the successively smaller patches. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP Hom NormDifferentialUP NormClassOneUP NormRegularity
  CurrentMapDifferential EuclideanRankOneInner EllipticLegendreSufficiency EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderLimit VectorDaniellHypotheses.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryChartZeroTraceTest BoundaryWeakGradientOnPatch.
From Giusti2003 Require Import BoundaryHomogeneousTangentialTrace BoundaryTangentialCommonPatch BoundaryHomogeneousNormalLayers.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialDerivativeIteration.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu := (measure_restrict Leb half).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ Int (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ Int (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation e := (@coordinate_basis R m).
Hypotheses (hHalf : measure_measurable Leb half) (hSepY : is_separable_normed_space GY)
  (hSepH : is_separable_normed_space GH).
Variables (A : S_m H R^o 2) (M0 c : R).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation rank_one := (@euclidean_rank_one_hom R m k).
Hypotheses (hM : 0 < M0) (hA : (op A <= M0%:E)%E) (hc : 0 < c)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank_one v w) (rank_one v w)).

Variable domain : nat -> set E.
Local Notation P j := (half `&` (domain j)).
Hypothesis hDomain : forall j x, domain j x -> norm_domain_interior NX (domain j) x.
Variables (eta : nat -> X -> R^o) (J : nat -> X -> Hom X R^o) (K : nat -> set E) (L : nat -> R).
Hypotheses (hEta : forall j, is_norm_class_one_field NX NS setT (eta j) (J j))
  (hInf : forall j, norm_class_all_orders GX GS half (eta j)) (hL : forall j, 0 <= L j)
  (hEtaB : forall j x, `|eta j x| <= 1) (hJ : forall j x y, `|J j x y| <= L j*NX y)
  (hK : forall j, compact (K j)) (hKD : forall j, K j `<=` domain j)
  (hOff : forall j x, ~ K j x -> eta j x=0 /\ J j x=0)
  (hPlateau : forall j x, P j.+1 x -> eta j x = 1 /\ J j x=0).
Variable mass : nat -> R.
Hypotheses (hMass : forall j, 0 <= mass j)
  (hMassE : forall j, (measure_restrict Leb (P j)) setT=(mass j)%:E)
  (hMeas : forall j, measure_measurable Leb (P j)).

Local Lemma giusti_10_5_iterated_patch_interior j x : P j x -> norm_domain_interior NX (P j) x.
Proof.
move=> [hx hx0].
have [d1 [h1 hY1]] := @giusti_8_5_flat_half_space_interior R n x hx.
have [d2 [h2 hY2]] := @hDomain j x hx0.
exists (Order.min d1 d2); split; first by rewrite lt_min h1 h2.
by move=> y; rewrite lt_min=> /andP[h1' h2']; split; [exact: hY1 y h1' | exact: hY2 y h2'].
Qed.
Local Notation W j i := (has_weak_derivative (@giusti_10_5_iterated_patch_interior j) (gt_one_coordinate_multiindex i)).

Definition giusti_10_5_homogeneous_trace_data j (u : X -> Y) (F : X -> H) :=
  (forall phi, is_elliptic_system_test (P j) phi -> Int (fun x => elliptic_form_value A (F x) (D phi x)) 0) /\
  exists (psi : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R),
    MY u a /\ MH F b /\ (forall i, is_elliptic_system_test half (psi i)) /\
    (forall i, MY (fun x => psi i x-u x) (a_j i)) /\
    (forall i, MH (fun x => D (psi i) x-F x) (b_j i)) /\ Lim a_j /\ Lim b_j.

Lemma giusti_10_5_homogeneous_trace_differentiation j (s : 'I_n) (u : X -> Y) (F : X -> H) :
  giusti_10_5_homogeneous_trace_data j u F ->
  exists (v : X -> Y) (Dv : X -> H),
    (forall l, W j.+1 (lift ord0 s) (fun x => u x l) (fun x => v x l)) /\
    (forall d l, W j.+1 (lift ord0 s) (fun x => F x (e d) l) (fun x => Dv x (e d) l)) /\
    (forall d l, W j.+1 d (fun x => v x l) (fun x => Dv x (e d) l)) /\
    giusti_10_5_homogeneous_trace_data j.+1 v Dv.
Proof.
move=> [hWeak [psi [a [b [a_j [b_j [hU [hF [hPsi [hVj [hFj [hLA hLB]]]]]]]]]]]].
have hUH : P j.+1 `<=` half by move=> x hx; exact hx.1.
have h := @giusti_10_5_homogeneous_tangential_trace R n k hHalf hSepY hSepH (eta j) (J j) (L j)
  (@hEta j) (@hInf j) (@hL j) (@hEtaB j) (@hJ j) (domain j) (K j) (@hDomain j) (@hK j) (@hKD j)
  (@hOff j) A M0 c hM hA hc hRank u F hWeak s (P j.+1) hUH (@hMeas j.+1)
  (@giusti_10_5_iterated_patch_interior j.+1) (@hPlateau j) (mass j.+1) (@hMass j.+1) (@hMassE j.+1)
  psi a b a_j b_j hPsi hU hF hVj hFj hLA hLB.
destruct h as (v & Dv & theta & p_j & q_j & p & q & hV1 & hF1 & hGrad & hTheta & hp_j & hq_j & hp & hq &
  hV & hDv & hBound & hEq).
exists v,Dv; split; first exact hV1.
split; first exact hF1.
split; first exact hGrad.
split; first exact hEq.
exists theta,p,q,p_j,q_j.
exact (conj hV (conj hDv (conj hTheta (conj hp_j (conj hq_j (conj hp hq)))))).
Qed.

Fixpoint giusti_10_5_tangential_derivative_chain j (word : seq 'I_n) (u : X -> Y) (F : X -> H) (v : X -> Y) (G : X -> H) {struct word} : Prop :=
  if word is s::w then
    exists (u1 : X -> Y) (F1 : X -> H),
      (forall l, W j.+1 (lift ord0 s) (fun x => u x l) (fun x => u1 x l)) /\
      (forall d l, W j.+1 (lift ord0 s) (fun x => F x (e d) l) (fun x => F1 x (e d) l)) /\
      giusti_10_5_tangential_derivative_chain j.+1 w u1 F1 v G
  else v=u /\ G=F.

Theorem giusti_10_5_iterated_tangential_trace (word : seq 'I_n) j (u : X -> Y) (F : X -> H) :
  giusti_10_5_homogeneous_trace_data j u F ->
  exists (v : X -> Y) (G : X -> H),
    giusti_10_5_tangential_derivative_chain j word u F v G /\
    giusti_10_5_homogeneous_trace_data (j+size word)%N v G.
Proof.
elim: word j u F=> [|s w IH] j u F h.
- exists u,F; by rewrite /= addn0.
have [a [B [ha [hB [_ hNext]]]]] := @giusti_10_5_homogeneous_trace_differentiation j s u F h.
have [v [G [hChain hEnd]]] := @IH j.+1 a B hNext.
exists v,G; split.
- exists a,B; exact (conj ha (conj hB hChain)).
by rewrite /= addnS -addSn.
Qed.

(** Choose the derivatives at each branch together. A word lists the
    last tangential differentiation at its head. All branches of the
    same length use the same smaller patch. *)
Theorem giusti_10_5_homogeneous_trace_tower (u : X -> Y) (F : X -> H) :
  giusti_10_5_homogeneous_trace_data 0 u F ->
  exists (v : seq 'I_n -> X -> Y) (G : seq 'I_n -> X -> H),
    v [::]=u /\ G [::]=F /\
    (forall w, giusti_10_5_homogeneous_trace_data (size w) (v w) (G w)) /\
    (forall w s l, W (size w).+1 (lift ord0 s) (fun x => v w x l) (fun x => v (s::w) x l)) /\
    (forall w s d l, W (size w).+1 (lift ord0 s) (fun x => G w x (e d) l) (fun x => G (s::w) x (e d) l)) /\
    (forall w s d l, W (size w).+1 d (fun x => v (s::w) x l) (fun x => G (s::w) x (e d) l)).
Proof.
move=> huF.
pose fields := ((X -> Y) * (X -> H))%type.
pose step (j : nat) (s : 'I_n) (a b : fields) :=
  giusti_10_5_homogeneous_trace_data j a.1 a.2 ->
  (forall l, W j.+1 (lift ord0 s) (fun x => a.1 x l) (fun x => b.1 x l)) /\
  (forall d l, W j.+1 (lift ord0 s) (fun x => a.2 x (e d) l) (fun x => b.2 x (e d) l)) /\
  (forall d l, W j.+1 d (fun x => b.1 x l) (fun x => b.2 x (e d) l)) /\
  giusti_10_5_homogeneous_trace_data j.+1 b.1 b.2.
have total (input : (nat * 'I_n * fields)%type) : exists b, step input.1.1 input.1.2 input.2 b.
  case: input=> [[j s] [a B]].
  case: (pselect (giusti_10_5_homogeneous_trace_data j a B))=> h.
  - have [b [C hC]] := @giusti_10_5_homogeneous_trace_differentiation j s a B h.
    by exists (b,C)=> _.
  by exists (a,B)=> h'; case: h.
have [next hNext] := choice total.
pose field := fix loop w : fields := if w is s::tail then next (size tail,s,loop tail) else (u,F).
have hData w : giusti_10_5_homogeneous_trace_data (size w) (field w).1 (field w).2.
  elim: w=> [|s w ih]; first exact huF.
  exact: (hNext (size w,s,field w) ih).2.2.2.
exists (fun w => (field w).1), (fun w => (field w).2).
split; first reflexivity.
split; first reflexivity.
split; first exact hData.
split.
- by move=> w s; exact: (hNext (size w,s,field w) (hData w)).1.
split.
- by move=> w s; exact: (hNext (size w,s,field w) (hData w)).2.1.
by move=> w s; exact: (hNext (size w,s,field w) (hData w)).2.2.1.
Qed.

(** Both parts of the constant-coefficient argument of Theorem 10.5
    on the same patch. Use consecutive cutoffs for the tangential
    words and (10.10) for each additional normal differentiation. *)
Theorem giusti_10_5_homogeneous_regularities d t (u : X -> Y) (F : X -> H) :
  giusti_10_5_homogeneous_trace_data 0 u F ->
  let U := P (d+t)%N in
  let hU := @giusti_10_5_iterated_patch_interior (d+t)%N in
  exists (v z : seq 'I_n -> X -> Y) (G H0 : seq 'I_n -> X -> H),
    v [::]=u /\ G [::]=F /\
    (forall w, giusti_10_5_homogeneous_trace_data (size w) (v w) (G w)) /\
    (forall w s l, W (size w).+1 (lift ord0 s) (fun x => v w x l) (fun x => v (s::w) x l)) /\
    (forall w i l, W (size w) i (fun x => v w x l) (fun x => G w x (e i) l)) /\
    @giusti_10_5_homogeneous_normal_chain R n k U hU d t v G z H0 /\
    @giusti_10_5_homogeneous_normal_layer R n k U hU A d z H0.
Proof.
move=> hTrace U hU.
have [v [G [ev [eG [hData [hV [hT hGrad]]]]]]] := @giusti_10_5_homogeneous_trace_tower u F hTrace.
have hUH j : P j `<=` half by move=> x hx; exact: hx.1.
have hNest j : P j.+1 `<=` P j.
  move=> x hx; split; first exact: hx.1.
  apply: (@hKD j x).
  case: (pselect (K j x))=> // hOffK.
  have he := (@hOff j x hOffK).1.
  by move: (@oner_neq0 R); rewrite -(@hPlateau j x hx).1 he eqxx.
have hSubset j b : (j <= b)%N -> P b `<=` P j.
  elim: b=> [|b ih] hb.
  - by move: hb; rewrite leqn0=> /eqP ->; exact: subset_refl.
  case: (eqVneq j b.+1)=> [->|hj]; first exact: subset_refl.
  have hLe : (j <= b)%N by rewrite -ltnS ltn_neqAle hj hb.
  exact: subset_trans (hNest b) (ih hLe).
have hWeak0 : forall i l, W 0 i (fun x => u x l) (fun x => F x (e i) l).
  destruct hTrace as (_ & theta & a & b & a_j & b_j & hu & hF & hTheta & hVj & hFj & hLa & hLb).
  exact: (@giusti_10_3_weak_gradient_on_patch R n k (P 0) (@giusti_10_5_iterated_patch_interior 0)
    (hMeas 0%N) (hUH 0%N) u F theta (mass 0%N) a b a_j b_j (hMass 0%N) (hMassE 0%N)
    hu.1 hu.2 hF.1 hF.2 hTheta hVj hFj hLa hLb).
have hGradAll w i l : W (size w) i (fun x => v w x l) (fun x => G w x (e i) l).
  case: w=> [|s w]; first by rewrite ev eG; exact: hWeak0 i l.
  exact: (@hGrad w s i l).
have hLayer : @giusti_10_5_homogeneous_normal_layer R n k U hU A (d+t)%N v G.
  apply: (@giusti_10_5_tangential_derivatives_on_common_patch R n k U half (fun j => P j) A (d+t)%N
    hU (hMeas (d+t)%N) (hUH (d+t)%N) giusti_10_5_iterated_patch_interior
    (fun j hj => @hSubset j (d+t)%N hj) v G).
  - move=> w _.
    have [_ [theta [a [b [a_j [b_j [_ [hg _]]]]]]]] := hData w.
    by exists b.
  - by move=> w _; exact: (hData w).1.
  - by move=> w i l _; exact: hGradAll w i l.
  by move=> w s i l _; exact: (@hT w s i l).
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have [z [H0 [hChain hFinal]]] := @giusti_10_5_homogeneous_iterated_normal_layers R n k U hU (hMeas (d+t)%N) A
  (mass (d+t)%N) c M0 (hMass (d+t)%N) (hMassE (d+t)%N) hc (ltW hM) hA hStrong d t v G hLayer.
by exists v,z,G,H0.
Qed.
End BoundaryTangentialDerivativeIteration.
