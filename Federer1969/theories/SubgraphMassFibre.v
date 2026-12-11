(** Federer (1969), 4.5.9 (1), proof on p. 486: "||S|| = H^n restricted
    im g ..., since g is univalent".  The full-fibre density eta of
    4.1.25, p. 383, for the univalent map g~ = g o pi_r and the field
    xi = 1_(-r,r)^n e_1^...^e_n has a single summand on every fibre, so
    |eta(y)| = 1 for y in g~((-r, r)^n) and eta(y) = 0 for every other
    y in the domain of eta. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  AlternatingForms AlternatingPairing PairingLinear CurrentSpaces
  CurrentCoefficientNorms EuclideanTopCurrentMass
  PartialFunctionUP PartialFunctionPostcomposition
  PartialFunctionExtensionUP PartialFibreNumericalSum NumericalSum
  NumericalSumSingleSupport CharacteristicFunctionUP
  CharacteristicFunctionSealed CurrentAreaFibreSumUP
  CurrentAreaFibreDensityUP CurrentAreaFibreDensitySealed
  CurrentAreaNormalisedImageSealed CurrentAreaNormalisedImageMass
  NormalTopSlab SubgraphGraphMap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassFibre.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation V := (exterior_power X n).
Local Notation VN := (@current_vector_mass R h2 (n + 1) n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable G : Z -> R.
Local Notation g := (subgraph_graph_map G).
Variable raw : Z -> exterior_power Z n.
Local Notation u := (@CurrentAreaNormalisedImage.value R n (n + 1) g raw).
Local Notation eta :=
  (@CurrentAreaFibreDensity.value R h2 Z (n + 1) n g u).

(** Source for [subgraph_graph_map_injective]: "since g is univalent",
    Federer 4.5.9, proof of (1), p. 486: p o g = 1_(R^n).  Supporting
    lemma. *)
Lemma subgraph_graph_map_injective : injective g.
Proof.
move=> x y e.
by rewrite -(subgraph_graph_projection G x) e subgraph_graph_projection.
Qed.

(** Source for [subgraph_fibre_density_graph]: for the univalent g the
    fibre g^(-1){g(x)} is {x}, so the full-fibre sum of 4.1.25, p. 383,
    reduces to its single summand u(x); Federer 4.5.9, proof of (1),
    p. 486.  Supporting lemma (supplied proof detail). *)
Lemma subgraph_fibre_density_graph x a :
  partial_function_graph u x a -> partial_function_graph eta (g x) a.
Proof.
move=> hxa.
apply/(@CurrentAreaFibreDensity.laws R h2 Z (n + 1) n g u) => alpha.
apply/(@partial_fibre_numerical_sum_graph R Z X g
  (@current_area_fibre_pairing_integrand R Z (n + 1) n u alpha)).
exists (fun _ => (pairing a alpha)%:E); split.
  move=> y /subgraph_graph_map_injective ->.
  by exists a.
apply: numerical_sum_single_support => // y /subgraph_graph_map_injective.
by move=> -> /eqP.
Qed.

(** Source for [subgraph_fibre_density_outside]: off im g every fibre
    is empty, so the fibre sum of 4.1.25, p. 383, vanishes; Federer
    4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_fibre_density_outside y :
  ~ range g y -> partial_function_graph eta y 0.
Proof.
move=> hy.
apply/(@CurrentAreaFibreDensity.laws R h2 Z (n + 1) n g u) => alpha.
apply/(@partial_fibre_numerical_sum_graph R Z X g
  (@current_area_fibre_pairing_integrand R Z (n + 1) n u alpha)).
exists (fun _ => 0%E); split; first by move=> x hx; case: hy; exists x.
have -> : [set x | g x = y] = set0.
  by apply/seteqP; split => x // hx; case: hy; exists x.
by rewrite numerical_sum_empty -pairing_leftE linear0.
Qed.

(** Source for [subgraph_fibre_density_source]: a point g(x) in the
    domain of eta has its single summand defined, i.e. x lies in the
    domain of u (4.1.25, p. 383: the sum is defined only when every
    summand is); Federer 4.5.9, proof of (1), p. 486.  Supporting
    lemma. *)
Lemma subgraph_fibre_density_source x :
  partial_function_domain eta (g x) -> exists a,
    partial_function_graph u x a /\ partial_function_graph eta (g x) a.
Proof.
move=> [v hv].
have := (@CurrentAreaFibreDensity.laws R h2 Z (n + 1) n g u (g x) v).1 hv 0.
move=> /(@partial_fibre_numerical_sum_graph R Z X g
  (@current_area_fibre_pairing_integrand R Z (n + 1) n u 0)).
move=> [w [hw _]]; have [a [hxa _]] := hw x erefl.
by exists a; split => //; exact: subgraph_fibre_density_graph.
Qed.

Variable Q : set Z.
Hypothesis hraw : forall x,
  raw x = @CharacteristicFunction.value R Z Q x *: top.

(** Source for [subgraph_fibre_density_mass]: |u(x)| = |xi(x)| =
    1_Q(x) |e_1^...^e_n| = 1_Q(x) (4.1.25, p. 383; 1.8.1); Federer
    4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_fibre_density_mass x a :
  partial_function_graph u x a ->
  VN a = @CharacteristicFunction.value R Z Q x.
Proof.
move=> /(@current_area_normalised_image_mass R h2 n (n + 1)) ->.
rewrite hraw (real_seminorm_scale (@current_vector_mass_real_norm R h2 n n).1).
rewrite euclidean_top_current_vector_mass_one mulr1.
have [hQ hQ'] := @CharacteristicFunction.laws R Z Q.
have [Qx|nQx] := pselect (Q x); first by rewrite hQ // normr1.
by rewrite hQ' // normr0.
Qed.

(** Source for [subgraph_fibre_density_inside]: |eta(y)| = 1 for y in
    g(Q) in the domain of eta, Federer 4.5.9, proof of (1), p. 486
    ("H^n restricted im g").  Supporting lemma. *)
Lemma subgraph_fibre_density_inside (w : X -> V) y :
  is_partial_function_total_extension eta w ->
  partial_function_domain eta y -> (g @` Q) y -> VN (w y) = 1.
Proof.
move=> hw hy [x hx ex]; subst y.
have [a [hxa hya]] := subgraph_fibre_density_source hy.
rewrite (hw _ _ hya) (subgraph_fibre_density_mass hxa).
by have [hQ _] := @CharacteristicFunction.laws R Z Q; rewrite hQ.
Qed.

(** Source for [subgraph_fibre_density_zero]: eta(y) = 0 for y off
    g(Q) in the domain of eta, Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma. *)
Lemma subgraph_fibre_density_zero (w : X -> V) y :
  is_partial_function_total_extension eta w ->
  partial_function_domain eta y -> ~ (g @` Q) y -> w y = 0.
Proof.
move=> hw hy hQy.
have [[x _ ex]|hr] := pselect (range g y); last first.
  exact: hw _ _ (subgraph_fibre_density_outside hr).
move: hy hQy; rewrite -ex => hy hQy.
have [a [hxa hya]] := subgraph_fibre_density_source hy.
rewrite (hw _ _ hya); apply: (@current_vector_mass_real_norm R h2 _ n).2.
rewrite (subgraph_fibre_density_mass hxa).
have [_ hQ'] := @CharacteristicFunction.laws R Z Q.
by apply: hQ' => hx; apply: hQy; exists x.
Qed.

End SubgraphMassFibre.
