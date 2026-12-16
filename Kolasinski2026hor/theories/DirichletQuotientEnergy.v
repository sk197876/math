(** MK2, Lemma 7.6. Pass the autonomous integral to the Hilbert
    space of weak gradient classes and apply the tangent estimate
    on the fixed measure space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanHomInnerCharts
  Hom RealNormUP NormClassOneUP HilbertFormCompactness InnerNorm InnerNormInequalities
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  SummableRealFunctionUP ModuleQuotient SubspaceCarrier.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct.
From MK2 Require Import DirichletEnergyEstimates.
From MK2 Require Import DirichletGradientFields DirichletEnergyIntegrability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletQuotientEnergy.
Variables (R : realType) (m k : nat) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation S := (@giusti_ltwo_subspace R X mu hm).
Local Notation F := (subspace_space S).
Local Notation nullF := (@giusti_ltwo_null_subspace R X mu hm).
Local Notation Q := (@module_quotient R F nullF).
Local Notation P := (GRing.Lmodule.clone R {ffun I -> Q} _).
Local Notation dQ := (@giusti_ltwo_quotient_pairing R X mu hm).
Local Notation B := (@giusti_product_pairing R Q I dQ).
Local Notation hP := (@giusti_product_inner_product R Q I dQ
  (@giusti_ltwo_quotient_inner_product R X mu hm)).
Local Notation N := (inner_norm hP).
Local Notation project := (@giusti_ltwo_field_projection R X I mu hm).
Local Notation W := (@mk2_7_6_gradient_field R m k X mu hm).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH hNS).
Local Notation DN f j x z := (has_norm_higher_differential NH ev ZN setT f j x z).
Variables (G : H -> R^o) (D : forall j, H -> Z j).
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Variables (c C mass : R).
Hypotheses (hc : 0 < c) (hG0 : 0 <= G 0) (hMass : 0 <= mass) (hMassE : mu setT = mass%:E).
Hypotheses (hGc : norm_class_zero NH NS setT G)
  (hBounds : forall v, c*(NH v)^+2/2 <= G v-G 0 <= C*(NH v)^+2/2)
  (hD : forall j x, DN G j x (D j x))
  (hDc : norm_class_zero NH (ZN 2%N) setT (D 2%N))
  (hDiag : forall x u, c*(NH u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (D 2%N x)
    <= C*(NH u)^+2).

Definition mk2_7_6_quotient_representative (u : P) : {ffun I -> F} :=
  [ffun i => repr (u i)].

Local Notation lift := mk2_7_6_quotient_representative.
Lemma mk2_7_6_quotient_representativeE (u : P) : project (lift u) = u.
Proof.
apply/ffunP=> i.
by rewrite /giusti_ltwo_field_projection /lift !ffunE quotient_projection_surjective.
Qed.

Local Definition energy_representative_value u (a : R) : Prop :=
  Int (fun x => G (W u x)) a /\
    G 0*mass+c*(N (project u))^+2/2 <= a <= G 0*mass+C*(N (project u))^+2/2.

Local Lemma energy_representative_integral u : exists a : R, energy_representative_value u a.
Proof.
apply: (@mk2_7_6_autonomous_energy_integrable R H NH GH G c C (ltW hc) hG0 hGc hBounds
  X mu hm mass hMassE).
- exact: (@mk2_7_6_gradient_field_measurable R m k X mu hm u).
exact: (@mk2_7_6_gradient_field_square R m k X mu hm u).
Qed.

(** The value is independent of the representatives of the weak derivatives. *)
Definition mk2_7_6_quotient_energy (u : P) : R :=
  fine (measure_upper_integral mu (real_total_integrand (fun x => G (W (lift u) x)))).

Local Notation E := mk2_7_6_quotient_energy.
Local Lemma energy_representative_valueE u a : energy_representative_value (lift u) a -> E u = a.
Proof.
move=> [ha _].
have hEq := measure_upper_integral_unique (measure_upper_integral_specification _ _) ha.2.1.
by rewrite /E hEq.
Qed.
Lemma mk2_7_6_quotient_energy_integral u : Int (fun x => G (W u x)) (E (project u)).
Proof.
have [a ha] := energy_representative_integral (lift (project u)).
rewrite (energy_representative_valueE ha).
have [hI _] := ha.
apply: (@measure_integral_almost_equal R X mu hm _ _ _ hI).
have hEq := @mk2_7_6_gradient_field_almost_equal R m k X mu hm (lift (project u)) u
  (mk2_7_6_quotient_representativeE _).
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hEq)=> x hx.
change (W (lift (project u)) x = W u x) in hx.
exists (G (W u x))%:E; by rewrite !real_total_integrand_graph hx.
Qed.

Lemma mk2_7_6_quotient_energy_bounds u :
  G 0*mass+c*(N u)^+2/2 <= E u <= G 0*mass+C*(N u)^+2/2.
Proof.
have [a ha] := energy_representative_integral (lift u).
rewrite (energy_representative_valueE ha).
have [_ h] := ha.
by rewrite mk2_7_6_quotient_representativeE in h.
Qed.

Theorem mk2_7_6_quotient_energy_coercive (b : P) a :
  exists M : R, 0 <= M /\ forall v : P, E (b+v) <= a -> N v <= M.
Proof.
pose M := 2*Num.max a 0/c+1+N b.
have hB0 : 0 <= G 0*mass := mulr_ge0 hG0 hMass.
have ha : 0 <= Num.max a 0 by rewrite le_max lexx orbT.
have hb : 0 <= N b := inner_norm_nonnegative hP b.
have hM : 0 <= M.
  rewrite /M.
  exact: addr_ge0 (addr_ge0 (divr_ge0 (mulr_ge0 (ler0n R 2) ha) (ltW hc)) ler01) hb.
exists M; split; first exact hM.
move=> v hv.
have h := le_trans (andP (mk2_7_6_quotient_energy_bounds (b+v))).1 hv.
have hA : c*(N (b+v))^+2 <= (Num.max a 0)*2.
  have hA0 : a <= Num.max a 0 by rewrite le_max lexx.
  have hDrop : c*(N (b+v))^+2/2 <= G 0*mass+c*(N (b+v))^+2/2.
    exact: ler_wpDl hB0 (lexx _).
  have hLe := le_trans hDrop (le_trans h hA0).
  by move: hLe; rewrite ler_pdivrMr ?ltr0n.
have hSquare : (N (b+v))^+2 <= 2*Num.max a 0/c.
  rewrite ler_pdivlMr //; by rewrite [(_ * c)]mulrC [2 * _]mulrC.
have hroot : N (b+v) <= (N (b+v))^+2+1.
  have hnon := inner_norm_nonnegative hP (b+v).
  case: (leP (N (b+v)) 1)=> hUnit.
  - exact: le_trans hUnit (ler_wpDl (sqr_ge0 _) (lexx _)).
  have hUnitProduct := @ler_wpM2l R (N (b+v)) hnon _ _ (ltW hUnit).
  rewrite mulr1 -expr2 in hUnitProduct.
  exact: le_trans hUnitProduct (ler_wpDr ler01 (lexx _)).
have hTri := @inner_norm_triangle R P B hP (b+v) (-b).
rewrite addrAC addrN add0r (real_seminorm_negate (inner_norm_real_norm hP).1) in hTri.
exact: le_trans hTri (lerD (le_trans hroot (lerD hSquare (lexx 1))) (lexx _)).
Qed.

Theorem mk2_7_6_quotient_energy_increment t u v l :
  Int (fun x=> DG (W u x) (W v x)) l ->
  c*t^+2*(N (project v))^+2/2 <= (E (project u+t*:project v) - E (project u) - t * l)
    <= C*t^+2*(N (project v))^+2/2.
Proof.
move=> hL.
have hI := mk2_7_6_quotient_energy_integral (u+t*:v).
rewrite (@mk2_7_6_gradient_field_projection_linear R m k X mu hm) in hI.
have e : (fun x => G (W (u+t*:v) x)) = (fun x => G (W u x+t*:W v x)).
  by apply: funext=> x; rewrite (@mk2_7_6_gradient_field_linear R m k X mu hm).
rewrite e in hI.
exact: (@mk2_7_6_dirichlet_energy_increment R H NH GH G D hD hDc c C hDiag
  X mu hm (W u) (W v) t _ _ l _ (mk2_7_6_quotient_energy_integral u) hI hL
  (@mk2_7_6_gradient_field_square R m k X mu hm v)).
Qed.
Theorem mk2_7_6_quotient_energy_stationary u v l :
  0 <= C -> Int (fun x => DG (W u x) (W v x)) l ->
  (forall t : R, E (project u) <= E (project u+t*:project v)) -> l = 0.
Proof.
move=> hC hL hMin.
apply: (@mk2_7_6_stationary_from_dirichlet_minimum R H NH GH G D hD hDc c C hDiag
  X mu hm (W u) (W v) (E (project u)) l ((N (project v))^+2) hC (sqr_ge0 _)
  (mk2_7_6_quotient_energy_integral u) hL
  (@mk2_7_6_gradient_field_square R m k X mu hm v)).
move=> t.
exists (E (project u+t*:project v)); split; first exact: hMin.
have h := mk2_7_6_quotient_energy_integral (u+t*:v).
rewrite (@mk2_7_6_gradient_field_projection_linear R m k X mu hm) in h.
have e : (fun x => G (W (u+t*:v) x)) = (fun x => G (W u x+t*:W v x)).
  by apply: funext=> x; rewrite (@mk2_7_6_gradient_field_linear R m k X mu hm).
by rewrite e in h.
Qed.
End DirichletQuotientEnergy.
