(** Giusti (2003), §10.4, pp. 369–370, equations (10.61) and (10.62).
    Poincaré turns a convergent sequence of actual smooth test gradients
    into a Cauchy sequence of values. Construct its L2 representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  Distributions ModuleQuotient SubspaceCarrier TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ExtendedRealOrderLimit RealErrorOrderLimit.
From GT2001 Require Import SobolevLpComplete.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct.
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional DirichletGradientRepresentatives.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletValueLimit.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation Tests := (GRing.Lmodule.clone R {ffun 'I_k -> DT} _).
Local Notation F := (GRing.Lmodule.clone R (T -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R T mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R T mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
Local Notation hValue := (@giusti_product_inner_product R Q [the finType of 'I_k] Bq hq).
Local Notation hGrad := (@giusti_product_inner_product R Q I Bq hq).
Local Notation NG := (inner_norm hGrad).
Local Notation Value := (@giusti_ltwo_field_projection R T [the finType of 'I_k] mu hm).
Local Notation G := (@giusti_10_15_dirichlet_gradient_embedding R m k U hU).
Local Notation values := (@giusti_10_61_test_values R m k U hU).
Local Notation valnorm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem giusti_10_62_dirichlet_values_from_gradient_limit (phi : nat -> Tests) (D : {ffun I -> Q}) (rho : R) :
  0 <= rho ->
  (forall psi, inner_norm hValue (Value (values psi)) <= rho * NG (G psi)) ->
  Lim (fun j => NG (G (phi j)-D)) ->
  exists u : X -> Y, forall i : 'I_k,
    L (fun x => u x i) /\ Lim (fun j => valnorm (fun x => tv (phi j i) x-u x i)).
Proof.
move=> hR hP hLim.
have hDist j l i : valnorm (fun x => tv (phi j i) x-tv (phi l i) x) <= rho*NG (G (phi j)-G (phi l)).
  have h := @giusti_10_15_gradient_coordinate_distance R T [the finType of 'I_k] mu hm
    (values (phi j)) (values (phi l)) i.
  rewrite !giusti_10_61_test_valuesE in h.
  apply: le_trans h _.
  have hVE : Value (values (phi j-phi l)) = Value (values (phi j))-Value (values (phi l)).
    have h := @giusti_10_61_test_value_projection_linear R m k U hU (-1) (phi l) (phi j).
    rewrite !scaleN1r [-(phi l)+phi j]addrC in h.
    rewrite [-(Value (values (phi l)))+Value (values (phi j))]addrC in h.
    exact h.
  have hQ := hP (phi j-phi l).
  have hGE : G (phi j-phi l) = G (phi j)-G (phi l) := linearB (hom_as_linear G) _ _.
  by rewrite hVE hGE in hQ.
have hCauchy i eps (he : 0 < eps) : exists J, forall j l,
    (J <= j)%N -> (J <= l)%N -> valnorm (fun x => tv (phi j i) x-tv (phi l i) x) < eps.
  pose delta := eps/(2*rho+1).
  have h2rho : 0 <= 2*rho := mulr_ge0 (@ler0n R 2) hR.
  have hDen : 0 < 2*rho+1.
    apply: lt_le_trans (ltr01 : (0:R) < 1) _.
    by move: (lerD h2rho (lexx (1:R))); rewrite add0r.
  have hDelta : 0 < delta by rewrite /delta divr_gt0.
  have [J hJ] := @extended_finite_order_limit_error R (fun j => NG (G (phi j)-D)) 0 delta hLim hDelta.
  exists J=> j l hj hl.
  have hNj : NG (G (phi j)-D) < delta.
    by move: (hJ j hj); rewrite subr0 (ger0_norm (inner_norm_nonnegative hGrad _)).
  have hNl : NG (G (phi l)-D) < delta.
    by move: (hJ l hl); rewrite subr0 (ger0_norm (inner_norm_nonnegative hGrad _)).
  have e : G (phi j)-G (phi l) = (G (phi j)-D)+(D-G (phi l)) by rewrite -addrA [(-D)+(D-G (phi l))]addrA addNr add0r.
  have hTri := @inner_norm_triangle R _ _ hGrad (G (phi j)-D) (D-G (phi l)).
  rewrite -e (real_seminorm_subtract (inner_norm_real_norm hGrad).1 D (G (phi l))) in hTri.
  have hN : NG (G (phi j)-G (phi l)) <= delta+delta.
    exact: le_trans hTri (lerD (ltW hNj) (ltW hNl)).
  apply: le_lt_trans (le_trans (hDist j l i) (ler_wpM2l hR hN)) _.
  have hEq : delta*(2*rho+1) = eps by rewrite /delta divfK // gt_eqF.
  have eBound : rho*(delta+delta) = delta*(2*rho) by ring.
  by rewrite eBound -hEq ltr_pM2l // ltrDl ltr01.
have hp : (1:R) <= 2 by rewrite ler1n.
have hEach i := @gt_7_5_total_scalar_lp_complete R T mu hm 2 hp
  (fun j => tv (phi j i))
  (fun j => eq_ind (valF (values (phi j) i)) L
    (@subspace_valP R F S (values (phi j) i)) _ (@giusti_10_61_test_valuesE R m k U hU (phi j) i))
  (hCauchy i).
have [u hu] := choice hEach.
exists (fun x => [ffun i => u i x])=> i.
have e : (fun x : X => [ffun i0 => u i0 x] i) = u i by apply: funext=> x; rewrite ffunE.
split; first by rewrite e; exact: (hu i).1.
have eLim : (fun j => (valnorm (fun x => tv (phi j i) x-[ffun i0 => u i0 x] i))%:E) =
    fun j => (valnorm (fun x => tv (phi j i) x-u i x))%:E.
  apply: funext=> j; congr (_%:E); congr (valnorm _).
  by apply: funext=> x; rewrite ffunE.
by rewrite eLim; exact: (hu i).2.
Qed.
End DirichletValueLimit.
