(** Giusti (2003), Theorem 10.5, p. 354. Actual quadratic-mean
    approximation by compact tests places the represented value and
    gradient pair in the closed test subspace. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology Hom RealNormUP
  HilbertFormCompactness NormDifferentialUP Distributions CurrentMapDifferential EllipticSystemForms
  ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  ExtendedRealOrderLimit RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure DirichletGradientRepresentatives DirichletVolumeFunctional
  DirichletTestGradientEmbedding DirichletValueGradientEmbedding DirichletValueGradientFields
  BoundaryTangentialTraceLimit.
From Giusti2003 Require Import BoundaryVectorTestCoordinates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualTraceClosure.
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

Theorem giusti_10_5_actual_trace_closure (v : {ffun 'I_k -> V}) (F0 : {ffun ('I_m * 'I_k)%type -> V})
    (u : X -> Y) (Du : X -> H) (theta : nat -> X -> Y) (a b : nat -> R) :
  (forall j x, valF (v j) x=u x j) ->
  (forall i j x, valF (F0 (i,j)) x=Du x (e i) j) ->
  (forall j, is_elliptic_system_test U (theta j)) ->
  (forall j, Int (fun x => (NY (theta j x-u x))^+2) (a j)) ->
  (forall j, Int (fun x => (NH (D (theta j) x-Du x))^+2) (b j)) ->
  Lim a -> Lim b -> W (pf (combine v F0)).
Proof.
move=> hV hF hT ha hb hLa hLb.
have [phi hPhi] := choice (fun j => @giusti_10_5_vector_test_coordinates R m k U hU (theta j) (hT j)).
apply: (@giusti_10_5_norm_limit_in_test_closure R Fields Tests B hJ G _ phi).
have eNorm j : (N (G (phi j)-pf (combine v F0)))^+2 = a j+b j.
  change ((N (pf (combine (tV (phi j)) (tG (phi j)))-pf (combine v F0)))^+2 = a j+b j).
  rewrite -giusti_ltwo_field_difference giusti_10_5_value_gradient_coordinates_subtract.
  apply: (@giusti_10_5_value_gradient_norm_square R m k U _ _
    (fun x => theta j x-u x) (fun x => D (theta j) x-Du x) (a j) (b j)).
  - move=> i x.
    have eA : (tV (phi j)-v) i = tV (phi j) i-v i by rewrite !ffunE.
    have eV : valF (tV (phi j) i-v i) = (fun y => valF (tV (phi j) i) y-valF (v i) y).
      by rewrite linearB.
    by rewrite eA eV (hPhi j).1 hV !ffunE.
  - move=> i l x.
    have eA : (tG (phi j)-F0) (i,l) = tG (phi j) (i,l)-F0 (i,l) by rewrite !ffunE.
    have eV : valF (tG (phi j) (i,l)-F0 (i,l)) =
        (fun y => valF (tG (phi j) (i,l)) y-valF (F0 (i,l)) y).
      by rewrite linearB.
    rewrite eA eV (hPhi j).2 hF.
    have eH : (D (theta j) x-Du x) (e i)+Du x (e i) = D (theta j) x (e i).
      by rewrite -hom_addE subrK.
    have eEntry : (D (theta j) x-Du x) (e i) = D (theta j) x (e i)-Du x (e i).
      by rewrite -eH addrK.
    by rewrite eEntry !ffunE.
  - exact: ha j.
  exact: hb j.
have hSum := @real_finite_order_limit_sum R a b 0 0 hLa hLb.
rewrite add0r in hSum.
apply: real_error_extended_order_limit=> epsilon he.
have [J0 hJ0] := @extended_finite_order_limit_error R (fun j => a j+b j) 0 (epsilon^+2) hSum (exprn_gt0 _ he).
exists J0=> j hj.
have hn := @inner_norm_nonnegative R Fields B hJ (G (phi j)-pf (combine v F0)).
have h := hJ0 j hj.
rewrite subr0 -eNorm (ger0_norm (sqr_ge0 (N (G (phi j)-pf (combine v F0))))) in h.
by rewrite subr0 (ger0_norm hn) -(ltr_sqr hn (ltW he)).
Qed.
End BoundaryActualTraceClosure.
