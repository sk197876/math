(** Giusti (2003), Theorem 10.5, p. 354. Recover the actual value
    and gradient fields from a member of the joint quadratic space.
    Distance from a compact test controls the two square errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology Hom RealNormUP
  HilbertFormCompactness NormDifferentialUP Distributions CurrentMapDifferential EllipticSystemForms
  EllipticSymbolOperator ClassOneWeakHarmonic ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct DirichletGradientAssembly DirichletGradientRepresentatives DirichletTestGradientEmbedding
  DirichletVolumeFunctional DirichletVectorTestAssembly DirichletValueGradientEmbedding DirichletValueGradientFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualTraceRepresentatives.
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
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Z := (@giusti_ltwo_null_subspace R E mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R E mu hm).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + ('I_m * 'I_k))%type].
Local Notation pf := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation hJ := (@giusti_product_inner_product R Q J Bq hq).
Local Notation N := (inner_norm hJ).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation combine := (@giusti_10_5_value_gradient_coordinates R m k U).

Theorem giusti_10_5_joined_field_representatives (w : {ffun J -> Q}) :
  exists (v : {ffun 'I_k -> V}) (F0 : {ffun I -> V}) (u : X -> Y) (Du : X -> H),
    pf (combine v F0)=w /\
    (forall j x, valF (v j) x=u x j) /\
    (forall i j x, valF (F0 (i,j)) x=Du x (e i) j).
Proof.
pose v : {ffun 'I_k -> V} := [ffun j => repr (w (inl j))].
pose F0 : {ffun I -> V} := [ffun ij => repr (w (inr ij))].
pose u (x : X) : Y := [ffun j => valF (v j) x].
pose Du (x : X) := @giusti_10_61_assemble_gradient R m k (fun i j => valF (F0 (i,j)) x).
exists v,F0,u,Du; split.
- by apply/ffunP=> -[j|ij]; rewrite /giusti_ltwo_field_projection /giusti_10_5_value_gradient_coordinates
    /v /F0 !ffunE quotient_projection_surjective.
split.
- by move=> j x; rewrite /u !ffunE.
by move=> i j x; rewrite /Du giusti_10_61_assembled_gradientE.
Qed.

Local Notation tV := (@giusti_10_61_test_values R m k U hU).
Local Notation tG := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation G := (@giusti_10_5_value_gradient_embedding R m k U hU).
Local Notation D f := (@current_map_differential R m k setT f).

Theorem giusti_10_5_joined_field_square_errors (v : {ffun 'I_k -> V}) (F0 : {ffun I -> V})
    (u : X -> Y) (Du : X -> H) (phi : {ffun 'I_k -> DT}) (f : X -> Y) :
  (forall j x, valF (v j) x=u x j) ->
  (forall i j x, valF (F0 (i,j)) x=Du x (e i) j) ->
  (forall j x, valF (tV phi j) x=f x j) ->
  (forall i j x, valF (tG phi (i,j)) x=D f x (e i) j) ->
  exists a b,
    Int (fun x => (NY (f x-u x))^+2) a /\
    Int (fun x => (NH (D f x-Du x))^+2) b /\
    0 <= a /\ 0 <= b /\ a+b = (N (G phi-pf (combine v F0)))^+2.
Proof.
move=> hV hF hTV hTG.
pose p := (tV phi-v : {ffun 'I_k -> V}).
pose A := (tG phi-F0 : {ffun I -> V}).
have hVE j x : valF (p j) x=(f x-u x) j.
  have ep : p j=tV phi j-v j by rewrite /p !ffunE.
  have ec : valF (tV phi j-v j) = fun y => valF (tV phi j) y-valF (v j) y by rewrite linearB.
  by rewrite ep ec hTV hV !ffunE.
have hGE i j x : valF (A (i,j)) x=(D f x-Du x) (e i) j.
  have el : (D f x-Du x) (e i)+Du x (e i)=D f x (e i) by rewrite -hom_addE subrK.
  have ep : A (i,j)=tG phi (i,j)-F0 (i,j) by rewrite /A !ffunE.
  have ec : valF (tG phi (i,j)-F0 (i,j)) =
    fun y => valF (tG phi (i,j)) y-valF (F0 (i,j)) y by rewrite linearB.
  have eEntry : (D f x-Du x) (e i) = D f x (e i)-Du x (e i).
    by rewrite -el addrK.
  by rewrite ep ec hTG hF eEntry !ffunE.
have hMomV := @giusti_ltwo_field_norm_integral R E [the finType of 'I_k] mu hm p.
have hMomA := @giusti_ltwo_field_norm_integral R E I mu hm A.
have eqV : (fun x => \sum_(j < k) (valF (p j) x)^+2) = fun x => (NY (f x-u x))^+2.
  apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> j _; rewrite hVE expr2.
have eqA : (fun x => \sum_(ij : I) (valF (A ij) x)^+2) = fun x => (NH (D f x-Du x))^+2.
  apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
  by apply: eq_bigr=> -[i j] _; rewrite hGE.
rewrite eqV in hMomV; rewrite eqA in hMomA.
pose a := (inner_norm (@giusti_product_inner_product R Q [the finType of 'I_k] Bq hq)
  (@giusti_ltwo_field_projection R E [the finType of 'I_k] mu hm p))^+2.
pose b := (inner_norm (@giusti_product_inner_product R Q I Bq hq)
  (@giusti_ltwo_field_projection R E I mu hm A))^+2.
exists a,b; split; first exact: hMomV.
split; first exact: hMomA.
split; first exact: sqr_ge0 _.
split; first exact: sqr_ge0 _.
change (a+b = (N (pf (combine (tV phi) (tG phi))-pf (combine v F0)))^+2).
rewrite -giusti_ltwo_field_difference giusti_10_5_value_gradient_coordinates_subtract.
symmetry.
exact: (@giusti_10_5_value_gradient_norm_square R m k U p A (fun x => f x-u x)
  (fun x => D f x-Du x) a b hVE hGE hMomV hMomA).
Qed.
End BoundaryActualTraceRepresentatives.
