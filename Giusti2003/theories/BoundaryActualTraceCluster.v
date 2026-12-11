(** Giusti (2003), Theorem 10.5, p. 354. Actual quadratic-mean
    bounds for a sequence of values and gradients give a joint weak
    cluster point with compact approximation in the same norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology Hom RealNormUP
  HilbertFormCompactness NormDifferentialUP Distributions CurrentMapDifferential EllipticSystemForms
  ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  MeasurableFunctionUP PartialFunctionBasic ExtendedRealOrderLimit RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure DirichletGradientRepresentatives DirichletVolumeFunctional
  DirichletTestGradientEmbedding DirichletValueGradientEmbedding DirichletValueGradientFields
  BoundaryTangentialTraceLimit DirichletVectorTestAssembly.
From Giusti2003 Require Import BoundaryVectorTestCoordinates BoundaryActualTraceClosure BoundaryActualTraceRepresentatives.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualTraceCluster.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set E)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation Tests := (GRing.Lmodule.clone R {ffun 'I_k -> DT} _).
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R E mu hm)).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R E mu hm).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation J := [the finType of ('I_k + ('I_m * 'I_k))%type].
Local Notation Fields := (GRing.Lmodule.clone R {ffun J -> Q} _).
Local Notation pf := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation B := (@giusti_product_pairing R Q J Bq).
Local Notation hJ := (@giusti_product_inner_product R Q J Bq hq).
Local Notation N := (inner_norm hJ).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation G := (@giusti_10_5_value_gradient_embedding R m k U hU).
Local Notation W := (@giusti_gradient_closure R Fields Tests B hJ G).
Local Notation combine := (@giusti_10_5_value_gradient_coordinates R m k U).
Local Notation tV := (@giusti_10_61_test_values R m k U hU).
Local Notation tG := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation D f := (@current_map_differential R m k setT f).

Local Notation YT := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation HT := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation assemble phi := (@giusti_10_61_assemble_vector_test R m k U hU phi).

Theorem giusti_10_5_actual_trace_cluster (u : nat -> X -> Y) (F0 : nat -> X -> H) (C : R) :
  0 <= C ->
  (forall j, exists a b, M YT (u j) /\ Int (SqY (u j)) a /\ M HT (F0 j) /\ Int (SqH (F0 j)) b /\ a+b <= C^+2) ->
  (forall j, exists (theta : nat -> X -> Y) (a b : nat -> R),
    (forall i, is_elliptic_system_test U (theta i)) /\
    (forall i, Int (SqY (fun x => theta i x-u j x)) (a i)) /\
    (forall i, Int (SqH (fun x => D (theta i) x-F0 j x)) (b i)) /\ Lim a /\ Lim b) ->
  exists (v : nat -> {ffun 'I_k -> V}) (F1 : nat -> {ffun ('I_m * 'I_k)%type -> V})
    (w : Fields) (v0 : X -> Y) (G0 : X -> H) (theta : nat -> X -> Y) (a b : nat -> R),
    (forall i j x, valF (v i j) x=u i x j) /\
    (forall i l j x, valF (F1 i (l,j)) x=F0 i x (e l) j) /\
    N w <= C /\ (forall i, is_elliptic_system_test U (theta i)) /\
    (forall i, Int (SqY (fun x => theta i x-v0 x)) (a i)) /\
    (forall i, Int (SqH (fun x => D (theta i) x-G0 x)) (b i)) /\ Lim a /\ Lim b /\
    (exists v1 F2, pf (combine v1 F2)=w /\
      (forall j x, valF (v1 j) x=v0 x j) /\
      (forall i j x, valF (F2 (i,j)) x=G0 x (e i) j)) /\
    forall (j0 : nat) (tests : seq Fields) (epsilon : R), 0 < epsilon ->
      exists j, (j0 <= j)%N /\ forall y, y \in tests -> `|B y (pf (combine (v j) (F1 j)))-B y w| < epsilon.
Proof.
move=> hC hUF hApprox.
have hStep j : exists v : {ffun 'I_k -> V} * {ffun ('I_m * 'I_k)%type -> V},
    (forall l x, valF (v.1 l) x=u j x l) /\
    (forall i l x, valF (v.2 (i,l)) x=F0 j x (e i) l) /\
    W (pf (combine v.1 v.2)) /\ N (pf (combine v.1 v.2)) <= C.
  have [a [b [hU0 [hA [hG [hB hSum]]]]]] := hUF j.
  have [v [F1 [hv [hF1 hN]]]] := @giusti_10_5_actual_value_gradient_coordinates R m k U (u j) (F0 j)
    a b hU0 hA hG hB.
  have [theta [p [q [hTheta [hp [hq [hLp hLq]]]]]]] := hApprox j.
  have hW := @giusti_10_5_actual_trace_closure R m k U hU v F1 (u j) (F0 j) theta p q hv hF1 hTheta hp hq hLp hLq.
  have hBound : N (pf (combine v F1)) <= C.
    by rewrite -(ler_sqr (inner_norm_nonnegative hJ _) hC) hN.
  exists (v,F1); exact: (conj hv (conj hF1 (conj hW hBound))).
have [vF hVF] := choice hStep.
pose v j := (vF j).1.
pose F1 j := (vF j).2.
pose q j : Fields := pf (combine (v j) (F1 j)).
have hH := @giusti_ltwo_field_hilbert R E J mu hm.
have hIn j : W (q j) /\ N (q j) <= C := (hVF j).2.2.
have hCluster0 := @giusti_10_5_tangential_trace_cluster R Fields Tests B hJ hH G q C hC hIn.
case: hCluster0=> w [phi [hw [hConv hCluster]]].
have [v1 [F2 [u0 [G0 [hRep [hU0 hG0]]]]]] := @giusti_10_5_joined_field_representatives R m k U w.
pose theta i := assemble (phi i).
have hTheta i : is_elliptic_system_test U (theta i) := @giusti_10_61_assemble_vector_test_compact R m k U hU (phi i).
have hError i : exists p : R*R,
    Int (SqY (fun x => theta i x-u0 x)) p.1 /\ Int (SqH (fun x => D (theta i) x-G0 x)) p.2 /\
    0 <= p.1 /\ 0 <= p.2 /\ p.1+p.2 = (N (G (phi i)-w))^+2.
  have [htV htG] := @giusti_10_5_assembled_test_coordinates R m k U hU (phi i).
  have [a [b [ha [hb [ha0 [hb0 he]]]]]] := @giusti_10_5_joined_field_square_errors R m k U hU
    v1 F2 u0 G0 (phi i) (theta i) hU0 hG0 htV htG.
  rewrite hRep in he.
  by exists (a,b).
have [ab hAB] := choice hError.
pose a i := (ab i).1.
pose b i := (ab i).2.
have hSquare : Lim (fun i => (N (G (phi i)-w))^+2).
  apply: real_error_extended_order_limit=> epsilon he.
  have hE : 0 < Num.sqrt epsilon by rewrite sqrtr_gt0.
  have [N0 h0] := @extended_finite_order_limit_error R (fun j => N (G (phi j)-w)) 0 _ hConv hE.
  exists N0=> i hi.
  have h := h0 i hi.
  have hn := inner_norm_nonnegative hJ (G (phi i)-w).
  rewrite subr0 (ger0_norm hn) -(ltr_sqr hn (ltW hE)) (sqr_sqrtr (ltW he)) in h.
  by rewrite subr0 (ger0_norm (sqr_ge0 _)).
have hA : Lim a.
  apply: (@real_integral_error_comparison_limit R _ _ 0 _ hSquare)=> i.
  have h := (hAB i).2.2.
  rewrite subr0 (ger0_norm h.1) -h.2.2 lerDl.
  exact h.2.1.
have hB : Lim b.
  apply: (@real_integral_error_comparison_limit R _ _ 0 _ hSquare)=> i.
  have h := (hAB i).2.2.
  rewrite subr0 (ger0_norm h.2.1) -h.2.2 lerDr.
  exact h.1.
exists v,F1,w,u0,G0,theta,a,b.
split; first exact (fun i => (hVF i).1).
split; first exact (fun i => (hVF i).2.1).
split; first exact hw.
split; first exact hTheta.
split; first exact (fun i => (hAB i).1).
split; first exact (fun i => (hAB i).2.1).
split; first exact hA.
split; first exact hB.
split; last exact hCluster.
exists v1,F2; exact (conj hRep (conj hU0 hG0)).
Qed.
End BoundaryActualTraceCluster.
