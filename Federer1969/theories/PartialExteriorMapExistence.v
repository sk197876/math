(** Federer (1969), 4.1.30, p. 388:
    existence of the exterior map of the
    actual partial linear differential. The original
    least-relation laws are independent. The already
    specified generated real span supplies an existence
    witness; a linear model proves its graph functional. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets.
From Federer Require Import Hom ModuleQuotient PartialFunctionUP
  ExteriorGrading ExteriorMaps ExteriorOperatorEstimate FiniteExteriorPowers
  GeneratedLinearSubspaceUP GeneratedLinearSubspaceSealed PartialExteriorMapUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [partial_exterior_map_exists_for_model]: each linear
    representative in 4.1.30, p. 388, induces the same exterior map
    on defined inputs. The exterior-word law of 1.3.1, p. 13,
    puts the generated linear relation inside the model's graph. *)
Theorem partial_exterior_map_exists_for_model (K : fieldType) (V W : lmodType K) m
    (d : partial_function V W) (D : Hom V W) :
  (forall v w, partial_function_graph d v w -> D v = w) ->
  exists f : partial_function (exterior_power V m) (exterior_power W m),
    @is_partial_exterior_map K V W m d f /\
    forall xi eta, partial_function_graph f xi eta ->
      exterior_power_map (hom_as_linear D) m xi = eta.
Proof.
move=> hD.
pose E:=exterior_power V m;pose F:=exterior_power W m.
pose P:=[the lmodType K of (E*F)%type].
pose generators:=@partial_exterior_word_generators K V W m d.
pose S:=@GeneratedLinearSubspace.value K P generators.
pose hS:=@GeneratedLinearSubspace.laws K P generators.
pose A:=exterior_power_map (hom_as_linear D) m.
have hZero:A 0=0:=linear0 A.
have hAdd:forall (p q:P),A p.1=p.2->A q.1=q.2->A (p+q).1=(p+q).2.
  move=>[x a] [y b] hx hy;change (A (x+y)=a+b).
  by rewrite linearD hx hy.
have hScale:forall c (p:P),A p.1=p.2->A (c*:p).1=(c*:p).2.
  move=>c [x y] hxy;change (A (c*:x)=c*:y).
  by rewrite linearZ hxy.
pose H:=@Subspace K P (fun p=>A p.1=p.2) hZero hAdd hScale.
have hGenerators:generators `<=` H.
  move=> [x y] [v [w [hx [hy hVW]]]].
  change (x = e_lambda v (ord_tuple m)) in hx.
  change (y = e_lambda w (ord_tuple m)) in hy.
  change (A x = y); rewrite hx hy /A exterior_map_indexed_product.
  have hValues:(fun i=>hom_as_linear D (v i))=w.
    apply: funext=> i; exact: (@hD (v i) (w i) (hVW i)).
  by rewrite hValues.
have hModel : S `<=` H := @generated_linear_subspace_least K P generators S hS H hGenerators.
have hSingle:forall x y z,S (x,y)->S (x,z)->y=z.
  move=>x y z hy hz.
  have hY : A x = y := @hModel (x,y) hy.
  have hZ : A x = z := @hModel (x,z) hz.
  exact: eq_trans (esym hY) hZ.
pose f:=@Build_partial_function E F (fun x y=>S (x,y)) hSingle.
exists f; split; last by move=> x y hXY; exact: (@hModel (x,y) hXY).
constructor.
- exact:subspace_zero S.
- move=>x y a b hX hY.
  exact:(@subspace_add K P S (x,a) (y,b) hX hY).
- move=>c x y hXY.
  exact:(@subspace_scale K P S c (x,y) hXY).
- move=> v w hVW; apply: (@generated_linear_subspace_contains K P generators S hS
    (e_lambda v (ord_tuple m),e_lambda w (ord_tuple m))).
  exists v,w;by split;last split.
- move=>L hL x y hXY.
  exact:(@generated_linear_subspace_least K P generators S hS L hL (x,y) hXY).
Qed.

(** Source for [partial_exterior_map_exists]: the original
    Lambda_m ap Dg in 4.1.30, p. 388,
    obtained from the universal exterior laws of
    1.3.1, p. 13. The chosen witness does
    not add values outside the generated partial domain. *)
Theorem partial_exterior_map_exists (K:fieldType) (V W:lmodType K) m
    (d:partial_function V W):
  has_partial_linear_representative d->
  exists f:partial_function (exterior_power V m) (exterior_power W m),
    @is_partial_exterior_map K V W m d f.
Proof.
move=> [D hD].
have [f [hf _]] := @partial_exterior_map_exists_for_model K V W m d D hD.
by exists f.
Qed.
