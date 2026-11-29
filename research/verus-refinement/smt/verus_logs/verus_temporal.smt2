(set-option :auto_config false)
(set-option :smt.mbqi false)
(set-option :smt.case_split 3)
(set-option :smt.qi.eager_threshold 100.0)
(set-option :smt.delay_units true)
(set-option :smt.arith.solver 2)
(set-option :smt.arith.nl false)
(set-option :pi.enabled false)
(set-option :rewriter.sort_disjunctions false)

;; Prelude

;; AIR prelude
(declare-sort %%Function%% 0)

(declare-sort FuelId 0)
(declare-sort Fuel 0)
(declare-const zero Fuel)
(declare-fun succ (Fuel) Fuel)
(declare-fun fuel_bool (FuelId) Bool)
(declare-fun fuel_bool_default (FuelId) Bool)
(declare-const fuel_defaults Bool)
(assert
 (=>
  fuel_defaults
  (forall ((id FuelId)) (!
    (= (fuel_bool id) (fuel_bool_default id))
    :pattern ((fuel_bool id))
    :qid prelude_fuel_defaults
    :skolemid skolem_prelude_fuel_defaults
))))
(declare-datatypes ((fndef 0)) (((fndef_singleton))))
(declare-sort Poly 0)
(declare-sort Height 0)
(declare-fun I (Int) Poly)
(declare-fun B (Bool) Poly)
(declare-fun R (Real) Poly)
(declare-fun F (fndef) Poly)
(declare-fun %I (Poly) Int)
(declare-fun %B (Poly) Bool)
(declare-fun %R (Poly) Real)
(declare-fun %F (Poly) fndef)
(declare-sort Type 0)
(declare-const BOOL Type)
(declare-const INT Type)
(declare-const NAT Type)
(declare-const REAL Type)
(declare-const CHAR Type)
(declare-const USIZE Type)
(declare-const ISIZE Type)
(declare-const TYPE%t%tuple%0. Type)
(declare-fun UINT (Int) Type)
(declare-fun SINT (Int) Type)
(declare-fun FLOAT (Int) Type)
(declare-fun CONST_INT (Int) Type)
(declare-fun CONST_BOOL (Bool) Type)
(declare-sort Dcr 0)
(declare-const $ Dcr)
(declare-const $slice Dcr)
(declare-const $dyn Dcr)
(declare-fun DST (Dcr) Dcr)
(declare-fun REF (Dcr) Dcr)
(declare-fun BOX (Dcr Type Dcr) Dcr)
(declare-fun RC (Dcr Type Dcr) Dcr)
(declare-fun ARC (Dcr Type Dcr) Dcr)
(declare-fun GHOST (Dcr) Dcr)
(declare-fun TRACKED (Dcr) Dcr)
(declare-fun NEVER (Dcr) Dcr)
(declare-fun CONST_PTR (Dcr) Dcr)
(declare-fun ARRAY (Dcr Type Dcr Type) Type)
(declare-fun MUTREF (Dcr Type) Type)
(declare-fun SLICE (Dcr Type) Type)
(declare-const STRSLICE Type)
(declare-const ALLOCATOR_GLOBAL Type)
(declare-fun PTR (Dcr Type) Type)
(declare-fun has_type (Poly Type) Bool)
(declare-fun sized (Dcr) Bool)
(declare-fun as_type (Poly Type) Poly)
(declare-fun mk_fun (Type %%Function%%) %%Function%%)
(declare-fun const_int (Type) Int)
(declare-fun const_bool (Type) Bool)
(declare-fun mut_ref_current% (Poly) Poly)
(declare-fun mut_ref_future% (Poly) Poly)
(declare-fun mut_ref_update_current% (Poly Poly) Poly)
(assert
 (forall ((m Poly) (arg Poly)) (!
   (= (mut_ref_current% (mut_ref_update_current% m arg)) arg)
   :pattern ((mut_ref_update_current% m arg))
   :qid prelude_mut_ref_update_current_current
   :skolemid skolem_prelude_mut_ref_update_current_current
)))
(assert
 (forall ((m Poly) (arg Poly)) (!
   (= (mut_ref_future% (mut_ref_update_current% m arg)) (mut_ref_future% m))
   :pattern ((mut_ref_update_current% m arg))
   :qid prelude_mut_ref_update_current_future
   :skolemid skolem_prelude_mut_ref_update_current_future
)))
(assert
 (forall ((m Poly) (d Dcr) (t Type)) (!
   (=>
    (has_type m (MUTREF d t))
    (has_type (mut_ref_current% m) t)
   )
   :pattern ((has_type m (MUTREF d t)) (mut_ref_current% m))
   :qid prelude_mut_ref_current_has_type
   :skolemid skolem_prelude_mut_ref_current_has_type
)))
(assert
 (forall ((m Poly) (d Dcr) (t Type)) (!
   (=>
    (has_type m (MUTREF d t))
    (has_type (mut_ref_future% m) t)
   )
   :pattern ((has_type m (MUTREF d t)) (mut_ref_future% m))
   :qid prelude_mut_ref_future_has_type
   :skolemid skolem_prelude_mut_ref_future_has_type
)))
(assert
 (forall ((m Poly) (d Dcr) (t Type) (arg Poly)) (!
   (=>
    (and
     (has_type m (MUTREF d t))
     (has_type arg t)
    )
    (has_type (mut_ref_update_current% m arg) (MUTREF d t))
   )
   :pattern ((has_type m (MUTREF d t)) (mut_ref_update_current% m arg))
   :qid prelude_mut_ref_update_has_type
   :skolemid skolem_prelude_mut_ref_update_has_type
)))
(assert
 (forall ((d Dcr)) (!
   (=>
    (sized d)
    (sized (DST d))
   )
   :pattern ((sized (DST d)))
   :qid prelude_sized_decorate_struct_inherit
   :skolemid skolem_prelude_sized_decorate_struct_inherit
)))
(assert
 (forall ((d Dcr)) (!
   (sized (REF d))
   :pattern ((sized (REF d)))
   :qid prelude_sized_decorate_ref
   :skolemid skolem_prelude_sized_decorate_ref
)))
(assert
 (forall ((d Dcr) (t Type) (d2 Dcr)) (!
   (sized (BOX d t d2))
   :pattern ((sized (BOX d t d2)))
   :qid prelude_sized_decorate_box
   :skolemid skolem_prelude_sized_decorate_box
)))
(assert
 (forall ((d Dcr) (t Type) (d2 Dcr)) (!
   (sized (RC d t d2))
   :pattern ((sized (RC d t d2)))
   :qid prelude_sized_decorate_rc
   :skolemid skolem_prelude_sized_decorate_rc
)))
(assert
 (forall ((d Dcr) (t Type) (d2 Dcr)) (!
   (sized (ARC d t d2))
   :pattern ((sized (ARC d t d2)))
   :qid prelude_sized_decorate_arc
   :skolemid skolem_prelude_sized_decorate_arc
)))
(assert
 (forall ((d Dcr)) (!
   (sized (GHOST d))
   :pattern ((sized (GHOST d)))
   :qid prelude_sized_decorate_ghost
   :skolemid skolem_prelude_sized_decorate_ghost
)))
(assert
 (forall ((d Dcr)) (!
   (sized (TRACKED d))
   :pattern ((sized (TRACKED d)))
   :qid prelude_sized_decorate_tracked
   :skolemid skolem_prelude_sized_decorate_tracked
)))
(assert
 (forall ((d Dcr)) (!
   (sized (NEVER d))
   :pattern ((sized (NEVER d)))
   :qid prelude_sized_decorate_never
   :skolemid skolem_prelude_sized_decorate_never
)))
(assert
 (forall ((d Dcr)) (!
   (sized (CONST_PTR d))
   :pattern ((sized (CONST_PTR d)))
   :qid prelude_sized_decorate_const_ptr
   :skolemid skolem_prelude_sized_decorate_const_ptr
)))
(assert
 (sized $)
)
(assert
 (forall ((i Int)) (!
   (= i (const_int (CONST_INT i)))
   :pattern ((CONST_INT i))
   :qid prelude_type_id_const_int
   :skolemid skolem_prelude_type_id_const_int
)))
(assert
 (forall ((b Bool)) (!
   (= b (const_bool (CONST_BOOL b)))
   :pattern ((CONST_BOOL b))
   :qid prelude_type_id_const_bool
   :skolemid skolem_prelude_type_id_const_bool
)))
(assert
 (forall ((b Bool)) (!
   (has_type (B b) BOOL)
   :pattern ((has_type (B b) BOOL))
   :qid prelude_has_type_bool
   :skolemid skolem_prelude_has_type_bool
)))
(assert
 (forall ((r Real)) (!
   (has_type (R r) REAL)
   :pattern ((has_type (R r) REAL))
   :qid prelude_has_type_real
   :skolemid skolem_prelude_has_type_real
)))
(assert
 (forall ((x Poly) (t Type)) (!
   (and
    (has_type (as_type x t) t)
    (=>
     (has_type x t)
     (= x (as_type x t))
   ))
   :pattern ((as_type x t))
   :qid prelude_as_type
   :skolemid skolem_prelude_as_type
)))
(assert
 (forall ((x Bool)) (!
   (= x (%B (B x)))
   :pattern ((B x))
   :qid prelude_unbox_box_bool
   :skolemid skolem_prelude_unbox_box_bool
)))
(assert
 (forall ((x Int)) (!
   (= x (%I (I x)))
   :pattern ((I x))
   :qid prelude_unbox_box_int
   :skolemid skolem_prelude_unbox_box_int
)))
(assert
 (forall ((x Real)) (!
   (= x (%R (R x)))
   :pattern ((R x))
   :qid prelude_unbox_box_real
   :skolemid skolem_prelude_unbox_box_real
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x BOOL)
    (= x (B (%B x)))
   )
   :pattern ((has_type x BOOL))
   :qid prelude_box_unbox_bool
   :skolemid skolem_prelude_box_unbox_bool
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x INT)
    (= x (I (%I x)))
   )
   :pattern ((has_type x INT))
   :qid prelude_box_unbox_int
   :skolemid skolem_prelude_box_unbox_int
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x NAT)
    (= x (I (%I x)))
   )
   :pattern ((has_type x NAT))
   :qid prelude_box_unbox_nat
   :skolemid skolem_prelude_box_unbox_nat
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x USIZE)
    (= x (I (%I x)))
   )
   :pattern ((has_type x USIZE))
   :qid prelude_box_unbox_usize
   :skolemid skolem_prelude_box_unbox_usize
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x ISIZE)
    (= x (I (%I x)))
   )
   :pattern ((has_type x ISIZE))
   :qid prelude_box_unbox_isize
   :skolemid skolem_prelude_box_unbox_isize
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (UINT bits))
    (= x (I (%I x)))
   )
   :pattern ((has_type x (UINT bits)))
   :qid prelude_box_unbox_uint
   :skolemid skolem_prelude_box_unbox_uint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (SINT bits))
    (= x (I (%I x)))
   )
   :pattern ((has_type x (SINT bits)))
   :qid prelude_box_unbox_sint
   :skolemid skolem_prelude_box_unbox_sint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (FLOAT bits))
    (= x (I (%I x)))
   )
   :pattern ((has_type x (FLOAT bits)))
   :qid prelude_box_unbox_float
   :skolemid skolem_prelude_box_unbox_float
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x CHAR)
    (= x (I (%I x)))
   )
   :pattern ((has_type x CHAR))
   :qid prelude_box_unbox_char
   :skolemid skolem_prelude_box_unbox_char
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x REAL)
    (= x (R (%R x)))
   )
   :pattern ((has_type x REAL))
   :qid prelude_box_unbox_real
   :skolemid skolem_prelude_box_unbox_real
)))
(declare-fun ext_eq (Bool Type Poly Poly) Bool)
(assert
 (forall ((deep Bool) (t Type) (x Poly) (y Poly)) (!
   (= (= x y) (ext_eq deep t x y))
   :pattern ((ext_eq deep t x y))
   :qid prelude_ext_eq
   :skolemid skolem_prelude_ext_eq
)))
(declare-const SZ Int)
(assert
 (or
  (= SZ 32)
  (= SZ 64)
))
(declare-fun uHi (Int) Int)
(declare-fun iLo (Int) Int)
(declare-fun iHi (Int) Int)
(assert
 (= (uHi 8) 256)
)
(assert
 (= (uHi 16) 65536)
)
(assert
 (= (uHi 32) 4294967296)
)
(assert
 (= (uHi 64) 18446744073709551616)
)
(assert
 (= (uHi 128) (+ 1 340282366920938463463374607431768211455))
)
(assert
 (= (iLo 8) (- 128))
)
(assert
 (= (iLo 16) (- 32768))
)
(assert
 (= (iLo 32) (- 2147483648))
)
(assert
 (= (iLo 64) (- 9223372036854775808))
)
(assert
 (= (iLo 128) (- 170141183460469231731687303715884105728))
)
(assert
 (= (iHi 8) 128)
)
(assert
 (= (iHi 16) 32768)
)
(assert
 (= (iHi 32) 2147483648)
)
(assert
 (= (iHi 64) 9223372036854775808)
)
(assert
 (= (iHi 128) 170141183460469231731687303715884105728)
)
(declare-fun nClip (Int) Int)
(declare-fun uClip (Int Int) Int)
(declare-fun iClip (Int Int) Int)
(declare-fun charClip (Int) Int)
(assert
 (forall ((i Int)) (!
   (and
    (<= 0 (nClip i))
    (=>
     (<= 0 i)
     (= i (nClip i))
   ))
   :pattern ((nClip i))
   :qid prelude_nat_clip
   :skolemid skolem_prelude_nat_clip
)))
(assert
 (forall ((bits Int) (i Int)) (!
   (and
    (<= 0 (uClip bits i))
    (< (uClip bits i) (uHi bits))
    (=>
     (and
      (<= 0 i)
      (< i (uHi bits))
     )
     (= i (uClip bits i))
   ))
   :pattern ((uClip bits i))
   :qid prelude_u_clip
   :skolemid skolem_prelude_u_clip
)))
(assert
 (forall ((bits Int) (i Int)) (!
   (and
    (<= (iLo bits) (iClip bits i))
    (< (iClip bits i) (iHi bits))
    (=>
     (and
      (<= (iLo bits) i)
      (< i (iHi bits))
     )
     (= i (iClip bits i))
   ))
   :pattern ((iClip bits i))
   :qid prelude_i_clip
   :skolemid skolem_prelude_i_clip
)))
(assert
 (forall ((i Int)) (!
   (and
    (or
     (and
      (<= 0 (charClip i))
      (<= (charClip i) 55295)
     )
     (and
      (<= 57344 (charClip i))
      (<= (charClip i) 1114111)
    ))
    (=>
     (or
      (and
       (<= 0 i)
       (<= i 55295)
      )
      (and
       (<= 57344 i)
       (<= i 1114111)
     ))
     (= i (charClip i))
   ))
   :pattern ((charClip i))
   :qid prelude_char_clip
   :skolemid skolem_prelude_char_clip
)))
(declare-fun uInv (Int Int) Bool)
(declare-fun iInv (Int Int) Bool)
(declare-fun charInv (Int) Bool)
(assert
 (forall ((bits Int) (i Int)) (!
   (= (uInv bits i) (and
     (<= 0 i)
     (< i (uHi bits))
   ))
   :pattern ((uInv bits i))
   :qid prelude_u_inv
   :skolemid skolem_prelude_u_inv
)))
(assert
 (forall ((bits Int) (i Int)) (!
   (= (iInv bits i) (and
     (<= (iLo bits) i)
     (< i (iHi bits))
   ))
   :pattern ((iInv bits i))
   :qid prelude_i_inv
   :skolemid skolem_prelude_i_inv
)))
(assert
 (forall ((i Int)) (!
   (= (charInv i) (or
     (and
      (<= 0 i)
      (<= i 55295)
     )
     (and
      (<= 57344 i)
      (<= i 1114111)
   )))
   :pattern ((charInv i))
   :qid prelude_char_inv
   :skolemid skolem_prelude_char_inv
)))
(assert
 (forall ((x Int)) (!
   (has_type (I x) INT)
   :pattern ((has_type (I x) INT))
   :qid prelude_has_type_int
   :skolemid skolem_prelude_has_type_int
)))
(assert
 (forall ((x Int)) (!
   (=>
    (<= 0 x)
    (has_type (I x) NAT)
   )
   :pattern ((has_type (I x) NAT))
   :qid prelude_has_type_nat
   :skolemid skolem_prelude_has_type_nat
)))
(assert
 (forall ((x Int)) (!
   (=>
    (uInv SZ x)
    (has_type (I x) USIZE)
   )
   :pattern ((has_type (I x) USIZE))
   :qid prelude_has_type_usize
   :skolemid skolem_prelude_has_type_usize
)))
(assert
 (forall ((x Int)) (!
   (=>
    (iInv SZ x)
    (has_type (I x) ISIZE)
   )
   :pattern ((has_type (I x) ISIZE))
   :qid prelude_has_type_isize
   :skolemid skolem_prelude_has_type_isize
)))
(assert
 (forall ((bits Int) (x Int)) (!
   (=>
    (uInv bits x)
    (has_type (I x) (UINT bits))
   )
   :pattern ((has_type (I x) (UINT bits)))
   :qid prelude_has_type_uint
   :skolemid skolem_prelude_has_type_uint
)))
(assert
 (forall ((bits Int) (x Int)) (!
   (=>
    (iInv bits x)
    (has_type (I x) (SINT bits))
   )
   :pattern ((has_type (I x) (SINT bits)))
   :qid prelude_has_type_sint
   :skolemid skolem_prelude_has_type_sint
)))
(assert
 (forall ((bits Int) (x Int)) (!
   (=>
    (uInv bits x)
    (has_type (I x) (FLOAT bits))
   )
   :pattern ((has_type (I x) (FLOAT bits)))
   :qid prelude_has_type_float
   :skolemid skolem_prelude_has_type_float
)))
(assert
 (forall ((x Int)) (!
   (=>
    (charInv x)
    (has_type (I x) CHAR)
   )
   :pattern ((has_type (I x) CHAR))
   :qid prelude_has_type_char
   :skolemid skolem_prelude_has_type_char
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x NAT)
    (<= 0 (%I x))
   )
   :pattern ((has_type x NAT))
   :qid prelude_unbox_int
   :skolemid skolem_prelude_unbox_int
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x USIZE)
    (uInv SZ (%I x))
   )
   :pattern ((has_type x USIZE))
   :qid prelude_unbox_usize
   :skolemid skolem_prelude_unbox_usize
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x CHAR)
    (charInv (%I x))
   )
   :pattern ((has_type x CHAR))
   :qid prelude_unbox_char
   :skolemid skolem_prelude_unbox_char
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x ISIZE)
    (iInv SZ (%I x))
   )
   :pattern ((has_type x ISIZE))
   :qid prelude_unbox_isize
   :skolemid skolem_prelude_unbox_isize
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (UINT bits))
    (uInv bits (%I x))
   )
   :pattern ((has_type x (UINT bits)))
   :qid prelude_unbox_uint
   :skolemid skolem_prelude_unbox_uint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (SINT bits))
    (iInv bits (%I x))
   )
   :pattern ((has_type x (SINT bits)))
   :qid prelude_unbox_sint
   :skolemid skolem_prelude_unbox_sint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (FLOAT bits))
    (uInv bits (%I x))
   )
   :pattern ((has_type x (FLOAT bits)))
   :qid prelude_unbox_float
   :skolemid skolem_prelude_unbox_float
)))
(declare-fun Add (Int Int) Int)
(declare-fun Sub (Int Int) Int)
(declare-fun Mul (Int Int) Int)
(declare-fun EucDiv (Int Int) Int)
(declare-fun EucMod (Int Int) Int)
(declare-fun RAdd (Real Real) Real)
(declare-fun RSub (Real Real) Real)
(declare-fun RMul (Real Real) Real)
(declare-fun RDiv (Real Real) Real)
(assert
 (forall ((x Int) (y Int)) (!
   (= (Add x y) (+ x y))
   :pattern ((Add x y))
   :qid prelude_add
   :skolemid skolem_prelude_add
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (Sub x y) (- x y))
   :pattern ((Sub x y))
   :qid prelude_sub
   :skolemid skolem_prelude_sub
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (Mul x y) (* x y))
   :pattern ((Mul x y))
   :qid prelude_mul
   :skolemid skolem_prelude_mul
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (EucDiv x y) (div x y))
   :pattern ((EucDiv x y))
   :qid prelude_eucdiv
   :skolemid skolem_prelude_eucdiv
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (EucMod x y) (mod x y))
   :pattern ((EucMod x y))
   :qid prelude_eucmod
   :skolemid skolem_prelude_eucmod
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RAdd x y) (+ x y))
   :pattern ((RAdd x y))
   :qid prelude_radd
   :skolemid skolem_prelude_radd
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RSub x y) (- x y))
   :pattern ((RSub x y))
   :qid prelude_rsub
   :skolemid skolem_prelude_rsub
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RMul x y) (* x y))
   :pattern ((RMul x y))
   :qid prelude_rmul
   :skolemid skolem_prelude_rmul
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RDiv x y) (/ x y))
   :pattern ((RDiv x y))
   :qid prelude_rdiv
   :skolemid skolem_prelude_rdiv
)))
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (and
     (<= 0 x)
     (<= 0 y)
    )
    (<= 0 (Mul x y))
   )
   :pattern ((Mul x y))
   :qid prelude_mul_nats
   :skolemid skolem_prelude_mul_nats
)))
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (and
     (<= 0 x)
     (< 0 y)
    )
    (and
     (<= 0 (EucDiv x y))
     (<= (EucDiv x y) x)
   ))
   :pattern ((EucDiv x y))
   :qid prelude_div_unsigned_in_bounds
   :skolemid skolem_prelude_div_unsigned_in_bounds
)))
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (and
     (<= 0 x)
     (< 0 y)
    )
    (and
     (<= 0 (EucMod x y))
     (< (EucMod x y) y)
   ))
   :pattern ((EucMod x y))
   :qid prelude_mod_unsigned_in_bounds
   :skolemid skolem_prelude_mod_unsigned_in_bounds
)))
(declare-fun bitxor (Poly Poly) Int)
(declare-fun bitand (Poly Poly) Int)
(declare-fun bitor (Poly Poly) Int)
(declare-fun bitshr (Poly Poly) Int)
(declare-fun bitshl (Poly Poly) Int)
(declare-fun bitnot (Poly) Int)
(assert
 (forall ((x Poly)) (!
   (= (bitnot x) (- (- 0 (%I x)) 1))
   :pattern ((bitnot x))
   :qid prelude_bit_not
   :skolemid skolem_prelude_bit_not
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (uInv bits (%I y))
    )
    (uInv bits (bitxor x y))
   )
   :pattern ((uClip bits (bitxor x y)))
   :qid prelude_bit_xor_u_inv
   :skolemid skolem_prelude_bit_xor_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (iInv bits (%I y))
    )
    (iInv bits (bitxor x y))
   )
   :pattern ((iClip bits (bitxor x y)))
   :qid prelude_bit_xor_i_inv
   :skolemid skolem_prelude_bit_xor_i_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (uInv bits (%I y))
    )
    (uInv bits (bitor x y))
   )
   :pattern ((uClip bits (bitor x y)))
   :qid prelude_bit_or_u_inv
   :skolemid skolem_prelude_bit_or_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (iInv bits (%I y))
    )
    (iInv bits (bitor x y))
   )
   :pattern ((iClip bits (bitor x y)))
   :qid prelude_bit_or_i_inv
   :skolemid skolem_prelude_bit_or_i_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (uInv bits (%I y))
    )
    (uInv bits (bitand x y))
   )
   :pattern ((uClip bits (bitand x y)))
   :qid prelude_bit_and_u_inv
   :skolemid skolem_prelude_bit_and_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (iInv bits (%I y))
    )
    (iInv bits (bitand x y))
   )
   :pattern ((iClip bits (bitand x y)))
   :qid prelude_bit_and_i_inv
   :skolemid skolem_prelude_bit_and_i_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (<= 0 (%I y))
    )
    (uInv bits (bitshr x y))
   )
   :pattern ((uClip bits (bitshr x y)))
   :qid prelude_bit_shr_u_inv
   :skolemid skolem_prelude_bit_shr_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (<= 0 (%I y))
    )
    (iInv bits (bitshr x y))
   )
   :pattern ((iClip bits (bitshr x y)))
   :qid prelude_bit_shr_i_inv
   :skolemid skolem_prelude_bit_shr_i_inv
)))
(declare-fun singular_mod (Int Int) Int)
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (not (= y 0))
    (= (EucMod x y) (singular_mod x y))
   )
   :pattern ((singular_mod x y))
   :qid prelude_singularmod
   :skolemid skolem_prelude_singularmod
)))
(declare-fun has_resolved (Dcr Type Poly) Bool)
(declare-fun closure_req (Type Dcr Type Poly Poly) Bool)
(declare-fun closure_ens (Type Dcr Type Poly Poly Poly) Bool)
(declare-fun closure_opens_invariants (Type Dcr Type Dcr Type Poly Poly) Poly)
(declare-fun default_ens (Type Dcr Type Poly Poly Poly) Bool)
(declare-fun height (Poly) Height)
(declare-fun height_lt (Height Height) Bool)
(declare-fun fun_from_recursive_field (Poly) Poly)
(declare-fun check_decrease_height (Poly Poly Bool) Bool)
(assert
 (forall ((cur Poly) (prev Poly) (otherwise Bool)) (!
   (= (check_decrease_height cur prev otherwise) (or
     (height_lt (height cur) (height prev))
     (and
      (= (height cur) (height prev))
      otherwise
   )))
   :pattern ((check_decrease_height cur prev otherwise))
   :qid prelude_check_decrease_height
   :skolemid skolem_prelude_check_decrease_height
)))
(assert
 (forall ((cur Int) (prev Int)) (!
   (= (height_lt (height (I cur)) (height (I prev))) (and
     (<= 0 cur)
     (< cur prev)
   ))
   :pattern ((height_lt (height (I cur)) (height (I prev))))
   :qid prelude_check_decrease_int_height
   :skolemid skolem_prelude_check_decrease_int_height
)))
(assert
 (forall ((x Height) (y Height)) (!
   (= (height_lt x y) (and
     ((_ partial-order 0) x y)
     (not (= x y))
   ))
   :pattern ((height_lt x y))
   :qid prelude_height_lt
   :skolemid skolem_prelude_height_lt
)))

;; MODULE 'module temporal'

;; Fuel
(declare-const fuel%vstd!t%function.axiom_fn_mut_call_requires. FuelId)
(declare-const fuel%vstd!t%function.axiom_fn_mut_call_ensures. FuelId)
(declare-const fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants. FuelId)
(declare-const fuel%counter!t%tla_defs.impl&%0.head. FuelId)
(declare-const fuel%counter!t%tla_defs.impl&%0.head_next. FuelId)
(declare-const fuel%counter!t%tla_defs.impl&%0.suffix. FuelId)
(declare-const fuel%counter!t%tla_defs.impl&%1.new. FuelId)
(declare-const fuel%counter!t%tla_defs.impl&%1.satisfied_by. FuelId)
(declare-const fuel%counter!t%tla_defs.impl&%1.and. FuelId)
(declare-const fuel%counter!t%tla_defs.lift_state. FuelId)
(declare-const fuel%counter!t%tla_defs.lift_action. FuelId)
(declare-const fuel%counter!t%tla_defs.always. FuelId)
(declare-const fuel%counter!t%plain.init. FuelId)
(declare-const fuel%counter!t%plain.incr. FuelId)
(declare-const fuel%counter!t%plain.stutter. FuelId)
(declare-const fuel%counter!t%plain.next. FuelId)
(declare-const fuel%counter!t%temporal.a_init. FuelId)
(declare-const fuel%counter!t%temporal.a_next. FuelId)
(declare-const fuel%counter!t%temporal.a_box_next. FuelId)
(declare-const fuel%counter!t%temporal.a_init_pred. FuelId)
(declare-const fuel%counter!t%temporal.a_next_pred. FuelId)
(declare-const fuel%counter!t%temporal.c_init_pred. FuelId)
(declare-const fuel%counter!t%temporal.c_next_pred. FuelId)
(declare-const fuel%counter!t%temporal.a_spec. FuelId)
(declare-const fuel%counter!t%temporal.c_spec. FuelId)
(declare-const fuel%counter!t%temporal.rmap. FuelId)
(declare-const fuel%counter!t%temporal.map_exec. FuelId)
(declare-const fuel%vstd!t%array.group_array_axioms. FuelId)
(declare-const fuel%vstd!t%function.group_function_axioms. FuelId)
(declare-const fuel%vstd!t%imap.group_imap_lemmas. FuelId)
(declare-const fuel%vstd!t%iset.group_iset_lemmas. FuelId)
(declare-const fuel%vstd!t%laws_cmp.group_laws_cmp. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%bool_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u8_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i8_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u16_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i16_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u32_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i32_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u64_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i64_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u128_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i128_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%usize_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%isize_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_1_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_2_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_3_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_4_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_5_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_6_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_7_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_8_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_9_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_10_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_11_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_12_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%box_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%rc_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%arc_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%layout.group_align_properties. FuelId)
(declare-const fuel%vstd!t%layout.group_layout_axioms. FuelId)
(declare-const fuel%vstd!t%map.group_map_lemmas. FuelId)
(declare-const fuel%vstd!t%multiset.group_multiset_axioms. FuelId)
(declare-const fuel%vstd!t%mut_ref.group_mut_ref_axioms. FuelId)
(declare-const fuel%vstd!t%raw_ptr.group_raw_ptr_axioms. FuelId)
(declare-const fuel%vstd!t%seq.group_seq_lemmas. FuelId)
(declare-const fuel%vstd!t%seq_lib.group_filter_ensures. FuelId)
(declare-const fuel%vstd!t%seq_lib.group_seq_lib_default. FuelId)
(declare-const fuel%vstd!t%set.group_set_lemmas. FuelId)
(declare-const fuel%vstd!t%set_lib.group_set_lib_default. FuelId)
(declare-const fuel%vstd!t%slice.group_slice_axioms. FuelId)
(declare-const fuel%vstd!t%string.group_string_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%bits.group_bits_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%borrow.group_borrow_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%control_flow.group_control_flow_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%iter.group_iter_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%manually_drop.group_manually_drop_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%btree.group_btree_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%hash.group_hash_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%range.group_range_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%vec.group_vec_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%vecdeque.group_vec_dequeue_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%nonzero.group_nonzero_axioms. FuelId)
(declare-const fuel%vstd!group_vstd_default. FuelId)
(assert
 (distinct fuel%vstd!t%function.axiom_fn_mut_call_requires. fuel%vstd!t%function.axiom_fn_mut_call_ensures.
  fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants. fuel%counter!t%tla_defs.impl&%0.head.
  fuel%counter!t%tla_defs.impl&%0.head_next. fuel%counter!t%tla_defs.impl&%0.suffix.
  fuel%counter!t%tla_defs.impl&%1.new. fuel%counter!t%tla_defs.impl&%1.satisfied_by.
  fuel%counter!t%tla_defs.impl&%1.and. fuel%counter!t%tla_defs.lift_state. fuel%counter!t%tla_defs.lift_action.
  fuel%counter!t%tla_defs.always. fuel%counter!t%plain.init. fuel%counter!t%plain.incr.
  fuel%counter!t%plain.stutter. fuel%counter!t%plain.next. fuel%counter!t%temporal.a_init.
  fuel%counter!t%temporal.a_next. fuel%counter!t%temporal.a_box_next. fuel%counter!t%temporal.a_init_pred.
  fuel%counter!t%temporal.a_next_pred. fuel%counter!t%temporal.c_init_pred. fuel%counter!t%temporal.c_next_pred.
  fuel%counter!t%temporal.a_spec. fuel%counter!t%temporal.c_spec. fuel%counter!t%temporal.rmap.
  fuel%counter!t%temporal.map_exec. fuel%vstd!t%array.group_array_axioms. fuel%vstd!t%function.group_function_axioms.
  fuel%vstd!t%imap.group_imap_lemmas. fuel%vstd!t%iset.group_iset_lemmas. fuel%vstd!t%laws_cmp.group_laws_cmp.
  fuel%vstd!t%laws_eq.t%bool_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u8_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i8_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u16_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i16_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u32_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i32_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u64_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i64_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u128_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i128_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%usize_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%isize_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_1_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_2_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_3_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_4_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_5_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_6_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_7_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_8_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_9_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_10_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_11_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_12_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%box_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%rc_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%arc_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.group_laws_eq. fuel%vstd!t%layout.group_align_properties. fuel%vstd!t%layout.group_layout_axioms.
  fuel%vstd!t%map.group_map_lemmas. fuel%vstd!t%multiset.group_multiset_axioms. fuel%vstd!t%mut_ref.group_mut_ref_axioms.
  fuel%vstd!t%raw_ptr.group_raw_ptr_axioms. fuel%vstd!t%seq.group_seq_lemmas. fuel%vstd!t%seq_lib.group_filter_ensures.
  fuel%vstd!t%seq_lib.group_seq_lib_default. fuel%vstd!t%set.group_set_lemmas. fuel%vstd!t%set_lib.group_set_lib_default.
  fuel%vstd!t%slice.group_slice_axioms. fuel%vstd!t%string.group_string_axioms. fuel%vstd!t%std_specs.t%bits.group_bits_axioms.
  fuel%vstd!t%std_specs.t%borrow.group_borrow_axioms. fuel%vstd!t%std_specs.t%control_flow.group_control_flow_axioms.
  fuel%vstd!t%std_specs.t%iter.group_iter_axioms. fuel%vstd!t%std_specs.t%manually_drop.group_manually_drop_axioms.
  fuel%vstd!t%std_specs.t%btree.group_btree_axioms. fuel%vstd!t%std_specs.t%hash.group_hash_axioms.
  fuel%vstd!t%std_specs.t%range.group_range_axioms. fuel%vstd!t%std_specs.t%vec.group_vec_axioms.
  fuel%vstd!t%std_specs.t%vecdeque.group_vec_dequeue_axioms. fuel%vstd!t%std_specs.t%nonzero.group_nonzero_axioms.
  fuel%vstd!group_vstd_default.
))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%function.group_function_axioms.)
  (and
   (fuel_bool_default fuel%vstd!t%function.axiom_fn_mut_call_requires.)
   (fuel_bool_default fuel%vstd!t%function.axiom_fn_mut_call_ensures.)
   (fuel_bool_default fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants.)
)))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%laws_eq.group_laws_eq.)
  (and
   (fuel_bool_default fuel%vstd!t%laws_eq.t%bool_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u8_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i8_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u16_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i16_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u32_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i32_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u64_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i64_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u128_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i128_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%usize_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%isize_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_1_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_2_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_3_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_4_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_5_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_6_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_7_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_8_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_9_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_10_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_11_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_12_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%box_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%rc_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%arc_laws.group_laws_eq.)
)))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%layout.group_layout_axioms.)
  (fuel_bool_default fuel%vstd!t%layout.group_align_properties.)
))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%seq_lib.group_seq_lib_default.)
  (fuel_bool_default fuel%vstd!t%seq_lib.group_filter_ensures.)
))
(assert
 (fuel_bool_default fuel%vstd!group_vstd_default.)
)
(assert
 (=>
  (fuel_bool_default fuel%vstd!group_vstd_default.)
  (and
   (fuel_bool_default fuel%vstd!t%seq.group_seq_lemmas.)
   (fuel_bool_default fuel%vstd!t%seq_lib.group_seq_lib_default.)
   (fuel_bool_default fuel%vstd!t%map.group_map_lemmas.)
   (fuel_bool_default fuel%vstd!t%set.group_set_lemmas.)
   (fuel_bool_default fuel%vstd!t%imap.group_imap_lemmas.)
   (fuel_bool_default fuel%vstd!t%iset.group_iset_lemmas.)
   (fuel_bool_default fuel%vstd!t%set_lib.group_set_lib_default.)
   (fuel_bool_default fuel%vstd!t%multiset.group_multiset_axioms.)
   (fuel_bool_default fuel%vstd!t%function.group_function_axioms.)
   (fuel_bool_default fuel%vstd!t%laws_eq.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_cmp.group_laws_cmp.)
   (fuel_bool_default fuel%vstd!t%slice.group_slice_axioms.)
   (fuel_bool_default fuel%vstd!t%array.group_array_axioms.)
   (fuel_bool_default fuel%vstd!t%string.group_string_axioms.)
   (fuel_bool_default fuel%vstd!t%raw_ptr.group_raw_ptr_axioms.)
   (fuel_bool_default fuel%vstd!t%layout.group_layout_axioms.)
   (fuel_bool_default fuel%vstd!t%mut_ref.group_mut_ref_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%range.group_range_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%bits.group_bits_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%control_flow.group_control_flow_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%manually_drop.group_manually_drop_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%iter.group_iter_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%nonzero.group_nonzero_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%borrow.group_borrow_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%vec.group_vec_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%vecdeque.group_vec_dequeue_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%hash.group_hash_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%btree.group_btree_axioms.)
)))

;; Trait-Decls
(declare-fun tr_bound%core!t%marker.t%Tuple. (Dcr Type) Bool)
(declare-fun tr_bound%core!t%ops.t%function.t%FnOnce. (Dcr Type Dcr Type) Bool)
(declare-fun tr_bound%core!t%ops.t%function.t%FnMut. (Dcr Type Dcr Type) Bool)
(declare-fun tr_bound%core!t%ops.t%function.t%Fn. (Dcr Type Dcr Type) Bool)
(declare-fun tr_bound%core!t%alloc.t%Allocator. (Dcr Type) Bool)

;; Associated-Type-Decls
(declare-fun proj%%core!t%ops.t%function.t%FnOnce./Output (Dcr Type Dcr Type) Dcr)
(declare-fun proj%core!t%ops.t%function.t%FnOnce./Output (Dcr Type Dcr Type) Type)

;; Datatypes
(declare-datatypes ((counter!t%tla_defs.t%Execution. 0) (counter!t%tla_defs.t%TempPred.
   0
  ) (counter!t%plain.t%CState. 0) (counter!t%temporal.t%AState. 0) (t%tuple%0. 0)
 ) (((counter!t%tla_defs.t%Execution./Execution (counter!t%tla_defs.t%Execution./Execution/?nat_to_state
     %%Function%%
   ))
  ) ((counter!t%tla_defs.t%TempPred./TempPred (counter!t%tla_defs.t%TempPred./TempPred/?pred
     %%Function%%
   ))
  ) ((counter!t%plain.t%CState./CState (counter!t%plain.t%CState./CState/?x Int)))
  ((counter!t%temporal.t%AState./AState (counter!t%temporal.t%AState./AState/?x Int)))
  ((t%tuple%0./tuple%0))
))
(declare-fun counter!t%tla_defs.t%Execution./Execution/nat_to_state (counter!t%tla_defs.t%Execution.)
 %%Function%%
)
(declare-fun counter!t%tla_defs.t%TempPred./TempPred/pred (counter!t%tla_defs.t%TempPred.)
 %%Function%%
)
(declare-fun counter!t%plain.t%CState./CState/x (counter!t%plain.t%CState.) Int)
(declare-fun counter!t%temporal.t%AState./AState/x (counter!t%temporal.t%AState.)
 Int
)
(declare-fun TYPE%t%fun%1. (Dcr Type Dcr Type) Type)
(declare-fun TYPE%t%fun%2. (Dcr Type Dcr Type Dcr Type) Type)
(declare-fun TYPE%counter!t%tla_defs.t%Execution. (Dcr Type) Type)
(declare-fun TYPE%counter!t%tla_defs.t%TempPred. (Dcr Type) Type)
(declare-const TYPE%counter!t%plain.t%CState. Type)
(declare-const TYPE%counter!t%temporal.t%AState. Type)
(declare-fun Poly%t%fun%1. (%%Function%%) Poly)
(declare-fun %Poly%t%fun%1. (Poly) %%Function%%)
(declare-fun Poly%t%fun%2. (%%Function%%) Poly)
(declare-fun %Poly%t%fun%2. (Poly) %%Function%%)
(declare-fun Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.t%Execution.)
 Poly
)
(declare-fun %Poly%counter!t%tla_defs.t%Execution. (Poly) counter!t%tla_defs.t%Execution.)
(declare-fun Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.t%TempPred.)
 Poly
)
(declare-fun %Poly%counter!t%tla_defs.t%TempPred. (Poly) counter!t%tla_defs.t%TempPred.)
(declare-fun Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState.) Poly)
(declare-fun %Poly%counter!t%plain.t%CState. (Poly) counter!t%plain.t%CState.)
(declare-fun Poly%counter!t%temporal.t%AState. (counter!t%temporal.t%AState.) Poly)
(declare-fun %Poly%counter!t%temporal.t%AState. (Poly) counter!t%temporal.t%AState.)
(declare-fun Poly%t%tuple%0. (t%tuple%0.) Poly)
(declare-fun %Poly%t%tuple%0. (Poly) t%tuple%0.)
(assert
 (forall ((x %%Function%%)) (!
   (= x (%Poly%t%fun%1. (Poly%t%fun%1. x)))
   :pattern ((Poly%t%fun%1. x))
   :qid internal_crate__fun__1_box_axiom_definition
   :skolemid skolem_internal_crate__fun__1_box_axiom_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (x Poly)) (!
   (=>
    (has_type x (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&))
    (= x (Poly%t%fun%1. (%Poly%t%fun%1. x)))
   )
   :pattern ((has_type x (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&)))
   :qid internal_crate__fun__1_unbox_axiom_definition
   :skolemid skolem_internal_crate__fun__1_unbox_axiom_definition
)))
(declare-fun %%apply%%0 (%%Function%% Poly) Poly)
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (x %%Function%%)) (!
   (=>
    (forall ((T%0 Poly)) (!
      (=>
       (has_type T%0 T%0&)
       (has_type (%%apply%%0 (mk_fun (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&) x) T%0) T%1&)
      )
      :pattern ((has_type (%%apply%%0 (mk_fun (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&) x) T%0)
        T%1&
      ))
      :qid internal_crate__fun__1_constructor_inner_definition
      :skolemid skolem_internal_crate__fun__1_constructor_inner_definition
    ))
    (has_type (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&) x)) (TYPE%t%fun%1.
      T%0&. T%0& T%1&. T%1&
   )))
   :pattern ((has_type (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&) x))
     (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&)
   ))
   :qid internal_crate__fun__1_constructor_definition
   :skolemid skolem_internal_crate__fun__1_constructor_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (T%0 Poly) (x %%Function%%))
  (!
   (=>
    (and
     (has_type (Poly%t%fun%1. x) (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&))
     (has_type T%0 T%0&)
    )
    (has_type (%%apply%%0 x T%0) T%1&)
   )
   :pattern ((%%apply%%0 x T%0) (has_type (Poly%t%fun%1. x) (TYPE%t%fun%1. T%0&. T%0& T%1&.
      T%1&
   )))
   :qid internal_crate__fun__1_apply_definition
   :skolemid skolem_internal_crate__fun__1_apply_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (T%0 Poly) (x %%Function%%))
  (!
   (=>
    (and
     (has_type (Poly%t%fun%1. x) (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&))
     (has_type T%0 T%0&)
    )
    (height_lt (height (%%apply%%0 x T%0)) (height (fun_from_recursive_field (Poly%t%fun%1.
        x
   )))))
   :pattern ((height (%%apply%%0 x T%0)) (has_type (Poly%t%fun%1. x) (TYPE%t%fun%1. T%0&.
      T%0& T%1&. T%1&
   )))
   :qid internal_crate__fun__1_height_apply_definition
   :skolemid skolem_internal_crate__fun__1_height_apply_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (deep Bool) (x Poly) (y Poly))
  (!
   (=>
    (and
     (has_type x (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&))
     (has_type y (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&))
     (forall ((T%0 Poly)) (!
       (=>
        (has_type T%0 T%0&)
        (ext_eq deep T%1& (%%apply%%0 (%Poly%t%fun%1. x) T%0) (%%apply%%0 (%Poly%t%fun%1. y)
          T%0
       )))
       :pattern ((ext_eq deep T%1& (%%apply%%0 (%Poly%t%fun%1. x) T%0) (%%apply%%0 (%Poly%t%fun%1.
           y
          ) T%0
       )))
       :qid internal_crate__fun__1_inner_ext_equal_definition
       :skolemid skolem_internal_crate__fun__1_inner_ext_equal_definition
    )))
    (ext_eq deep (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&) x y)
   )
   :pattern ((ext_eq deep (TYPE%t%fun%1. T%0&. T%0& T%1&. T%1&) x y))
   :qid internal_crate__fun__1_ext_equal_definition
   :skolemid skolem_internal_crate__fun__1_ext_equal_definition
)))
(assert
 (forall ((x %%Function%%)) (!
   (= x (%Poly%t%fun%2. (Poly%t%fun%2. x)))
   :pattern ((Poly%t%fun%2. x))
   :qid internal_crate__fun__2_box_axiom_definition
   :skolemid skolem_internal_crate__fun__2_box_axiom_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (T%2&. Dcr) (T%2& Type) (x
    Poly
   )
  ) (!
   (=>
    (has_type x (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&))
    (= x (Poly%t%fun%2. (%Poly%t%fun%2. x)))
   )
   :pattern ((has_type x (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&)))
   :qid internal_crate__fun__2_unbox_axiom_definition
   :skolemid skolem_internal_crate__fun__2_unbox_axiom_definition
)))
(declare-fun %%apply%%1 (%%Function%% Poly Poly) Poly)
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (T%2&. Dcr) (T%2& Type) (x
    %%Function%%
   )
  ) (!
   (=>
    (forall ((T%0 Poly) (T%1 Poly)) (!
      (=>
       (and
        (has_type T%0 T%0&)
        (has_type T%1 T%1&)
       )
       (has_type (%%apply%%1 (mk_fun (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&) x) T%0
         T%1
        ) T%2&
      ))
      :pattern ((has_type (%%apply%%1 (mk_fun (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&)
          x
         ) T%0 T%1
        ) T%2&
      ))
      :qid internal_crate__fun__2_constructor_inner_definition
      :skolemid skolem_internal_crate__fun__2_constructor_inner_definition
    ))
    (has_type (Poly%t%fun%2. (mk_fun (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&) x))
     (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&)
   ))
   :pattern ((has_type (Poly%t%fun%2. (mk_fun (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&.
        T%2&
       ) x
      )
     ) (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&)
   ))
   :qid internal_crate__fun__2_constructor_definition
   :skolemid skolem_internal_crate__fun__2_constructor_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (T%2&. Dcr) (T%2& Type) (T%0
    Poly
   ) (T%1 Poly) (x %%Function%%)
  ) (!
   (=>
    (and
     (has_type (Poly%t%fun%2. x) (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&))
     (has_type T%0 T%0&)
     (has_type T%1 T%1&)
    )
    (has_type (%%apply%%1 x T%0 T%1) T%2&)
   )
   :pattern ((%%apply%%1 x T%0 T%1) (has_type (Poly%t%fun%2. x) (TYPE%t%fun%2. T%0&. T%0&
      T%1&. T%1& T%2&. T%2&
   )))
   :qid internal_crate__fun__2_apply_definition
   :skolemid skolem_internal_crate__fun__2_apply_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (T%2&. Dcr) (T%2& Type) (T%0
    Poly
   ) (T%1 Poly) (x %%Function%%)
  ) (!
   (=>
    (and
     (has_type (Poly%t%fun%2. x) (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&))
     (has_type T%0 T%0&)
     (has_type T%1 T%1&)
    )
    (height_lt (height (%%apply%%1 x T%0 T%1)) (height (fun_from_recursive_field (Poly%t%fun%2.
        x
   )))))
   :pattern ((height (%%apply%%1 x T%0 T%1)) (has_type (Poly%t%fun%2. x) (TYPE%t%fun%2.
      T%0&. T%0& T%1&. T%1& T%2&. T%2&
   )))
   :qid internal_crate__fun__2_height_apply_definition
   :skolemid skolem_internal_crate__fun__2_height_apply_definition
)))
(assert
 (forall ((T%0&. Dcr) (T%0& Type) (T%1&. Dcr) (T%1& Type) (T%2&. Dcr) (T%2& Type) (deep
    Bool
   ) (x Poly) (y Poly)
  ) (!
   (=>
    (and
     (has_type x (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&))
     (has_type y (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&))
     (forall ((T%0 Poly) (T%1 Poly)) (!
       (=>
        (and
         (has_type T%0 T%0&)
         (has_type T%1 T%1&)
        )
        (ext_eq deep T%2& (%%apply%%1 (%Poly%t%fun%2. x) T%0 T%1) (%%apply%%1 (%Poly%t%fun%2.
           y
          ) T%0 T%1
       )))
       :pattern ((ext_eq deep T%2& (%%apply%%1 (%Poly%t%fun%2. x) T%0 T%1) (%%apply%%1 (%Poly%t%fun%2.
           y
          ) T%0 T%1
       )))
       :qid internal_crate__fun__2_inner_ext_equal_definition
       :skolemid skolem_internal_crate__fun__2_inner_ext_equal_definition
    )))
    (ext_eq deep (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&) x y)
   )
   :pattern ((ext_eq deep (TYPE%t%fun%2. T%0&. T%0& T%1&. T%1& T%2&. T%2&) x y))
   :qid internal_crate__fun__2_ext_equal_definition
   :skolemid skolem_internal_crate__fun__2_ext_equal_definition
)))
(assert
 (forall ((x counter!t%tla_defs.t%Execution.)) (!
   (= x (%Poly%counter!t%tla_defs.t%Execution. (Poly%counter!t%tla_defs.t%Execution. x)))
   :pattern ((Poly%counter!t%tla_defs.t%Execution. x))
   :qid internal_counter__tla_defs__Execution_box_axiom_definition
   :skolemid skolem_internal_counter__tla_defs__Execution_box_axiom_definition
)))
(assert
 (forall ((T&. Dcr) (T& Type) (x Poly)) (!
   (=>
    (has_type x (TYPE%counter!t%tla_defs.t%Execution. T&. T&))
    (= x (Poly%counter!t%tla_defs.t%Execution. (%Poly%counter!t%tla_defs.t%Execution. x)))
   )
   :pattern ((has_type x (TYPE%counter!t%tla_defs.t%Execution. T&. T&)))
   :qid internal_counter__tla_defs__Execution_unbox_axiom_definition
   :skolemid skolem_internal_counter__tla_defs__Execution_unbox_axiom_definition
)))
(assert
 (forall ((T&. Dcr) (T& Type) (_nat_to_state! %%Function%%)) (!
   (=>
    (has_type (Poly%t%fun%1. _nat_to_state!) (TYPE%t%fun%1. $ NAT T&. T&))
    (has_type (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.t%Execution./Execution
       _nat_to_state!
      )
     ) (TYPE%counter!t%tla_defs.t%Execution. T&. T&)
   ))
   :pattern ((has_type (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.t%Execution./Execution
       _nat_to_state!
      )
     ) (TYPE%counter!t%tla_defs.t%Execution. T&. T&)
   ))
   :qid internal_counter!t__tla_defs.t__Execution./Execution_constructor_definition
   :skolemid skolem_internal_counter!t__tla_defs.t__Execution./Execution_constructor_definition
)))
(assert
 (forall ((x counter!t%tla_defs.t%Execution.)) (!
   (= (counter!t%tla_defs.t%Execution./Execution/nat_to_state x) (counter!t%tla_defs.t%Execution./Execution/?nat_to_state
     x
   ))
   :pattern ((counter!t%tla_defs.t%Execution./Execution/nat_to_state x))
   :qid internal_counter!t__tla_defs.t__Execution./Execution/nat_to_state_accessor_definition
   :skolemid skolem_internal_counter!t__tla_defs.t__Execution./Execution/nat_to_state_accessor_definition
)))
(assert
 (forall ((T&. Dcr) (T& Type) (x Poly)) (!
   (=>
    (has_type x (TYPE%counter!t%tla_defs.t%Execution. T&. T&))
    (has_type (Poly%t%fun%1. (counter!t%tla_defs.t%Execution./Execution/nat_to_state (%Poly%counter!t%tla_defs.t%Execution.
        x
      ))
     ) (TYPE%t%fun%1. $ NAT T&. T&)
   ))
   :pattern ((counter!t%tla_defs.t%Execution./Execution/nat_to_state (%Poly%counter!t%tla_defs.t%Execution.
      x
     )
    ) (has_type x (TYPE%counter!t%tla_defs.t%Execution. T&. T&))
   )
   :qid internal_counter!t__tla_defs.t__Execution./Execution/nat_to_state_invariant_definition
   :skolemid skolem_internal_counter!t__tla_defs.t__Execution./Execution/nat_to_state_invariant_definition
)))
(assert
 (forall ((x counter!t%tla_defs.t%Execution.)) (!
   (=>
    (is-counter!t%tla_defs.t%Execution./Execution x)
    (height_lt (height (Poly%t%fun%1. (counter!t%tla_defs.t%Execution./Execution/nat_to_state
        x
      ))
     ) (height (Poly%counter!t%tla_defs.t%Execution. x))
   ))
   :pattern ((height (Poly%t%fun%1. (counter!t%tla_defs.t%Execution./Execution/nat_to_state
       x
   ))))
   :qid prelude_datatype_height_counter!t%tla_defs.t%Execution./Execution/nat_to_state
   :skolemid skolem_prelude_datatype_height_counter!t%tla_defs.t%Execution./Execution/nat_to_state
)))
(assert
 (forall ((x counter!t%tla_defs.t%TempPred.)) (!
   (= x (%Poly%counter!t%tla_defs.t%TempPred. (Poly%counter!t%tla_defs.t%TempPred. x)))
   :pattern ((Poly%counter!t%tla_defs.t%TempPred. x))
   :qid internal_counter__tla_defs__TempPred_box_axiom_definition
   :skolemid skolem_internal_counter__tla_defs__TempPred_box_axiom_definition
)))
(assert
 (forall ((T&. Dcr) (T& Type) (x Poly)) (!
   (=>
    (has_type x (TYPE%counter!t%tla_defs.t%TempPred. T&. T&))
    (= x (Poly%counter!t%tla_defs.t%TempPred. (%Poly%counter!t%tla_defs.t%TempPred. x)))
   )
   :pattern ((has_type x (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)))
   :qid internal_counter__tla_defs__TempPred_unbox_axiom_definition
   :skolemid skolem_internal_counter__tla_defs__TempPred_unbox_axiom_definition
)))
(assert
 (forall ((T&. Dcr) (T& Type) (_pred! %%Function%%)) (!
   (=>
    (has_type (Poly%t%fun%1. _pred!) (TYPE%t%fun%1. $ (TYPE%counter!t%tla_defs.t%Execution.
       T&. T&
      ) $ BOOL
    ))
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.t%TempPred./TempPred
       _pred!
      )
     ) (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)
   ))
   :pattern ((has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.t%TempPred./TempPred
       _pred!
      )
     ) (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)
   ))
   :qid internal_counter!t__tla_defs.t__TempPred./TempPred_constructor_definition
   :skolemid skolem_internal_counter!t__tla_defs.t__TempPred./TempPred_constructor_definition
)))
(assert
 (forall ((x counter!t%tla_defs.t%TempPred.)) (!
   (= (counter!t%tla_defs.t%TempPred./TempPred/pred x) (counter!t%tla_defs.t%TempPred./TempPred/?pred
     x
   ))
   :pattern ((counter!t%tla_defs.t%TempPred./TempPred/pred x))
   :qid internal_counter!t__tla_defs.t__TempPred./TempPred/pred_accessor_definition
   :skolemid skolem_internal_counter!t__tla_defs.t__TempPred./TempPred/pred_accessor_definition
)))
(assert
 (forall ((T&. Dcr) (T& Type) (x Poly)) (!
   (=>
    (has_type x (TYPE%counter!t%tla_defs.t%TempPred. T&. T&))
    (has_type (Poly%t%fun%1. (counter!t%tla_defs.t%TempPred./TempPred/pred (%Poly%counter!t%tla_defs.t%TempPred.
        x
      ))
     ) (TYPE%t%fun%1. $ (TYPE%counter!t%tla_defs.t%Execution. T&. T&) $ BOOL)
   ))
   :pattern ((counter!t%tla_defs.t%TempPred./TempPred/pred (%Poly%counter!t%tla_defs.t%TempPred.
      x
     )
    ) (has_type x (TYPE%counter!t%tla_defs.t%TempPred. T&. T&))
   )
   :qid internal_counter!t__tla_defs.t__TempPred./TempPred/pred_invariant_definition
   :skolemid skolem_internal_counter!t__tla_defs.t__TempPred./TempPred/pred_invariant_definition
)))
(assert
 (forall ((x counter!t%tla_defs.t%TempPred.)) (!
   (=>
    (is-counter!t%tla_defs.t%TempPred./TempPred x)
    (height_lt (height (Poly%t%fun%1. (counter!t%tla_defs.t%TempPred./TempPred/pred x)))
     (height (Poly%counter!t%tla_defs.t%TempPred. x))
   ))
   :pattern ((height (Poly%t%fun%1. (counter!t%tla_defs.t%TempPred./TempPred/pred x))))
   :qid prelude_datatype_height_counter!t%tla_defs.t%TempPred./TempPred/pred
   :skolemid skolem_prelude_datatype_height_counter!t%tla_defs.t%TempPred./TempPred/pred
)))
(assert
 (forall ((x counter!t%tla_defs.t%TempPred.)) (!
   (=>
    (is-counter!t%tla_defs.t%TempPred./TempPred x)
    (height_lt (height (fun_from_recursive_field (Poly%t%fun%1. (counter!t%tla_defs.t%TempPred./TempPred/pred
         x
      )))
     ) (height (Poly%counter!t%tla_defs.t%TempPred. x))
   ))
   :pattern ((height (fun_from_recursive_field (Poly%t%fun%1. (counter!t%tla_defs.t%TempPred./TempPred/pred
        x
   )))))
   :qid prelude_datatype_height_counter!t%tla_defs.t%TempPred./TempPred/pred
   :skolemid skolem_prelude_datatype_height_counter!t%tla_defs.t%TempPred./TempPred/pred
)))
(assert
 (forall ((x counter!t%plain.t%CState.)) (!
   (= x (%Poly%counter!t%plain.t%CState. (Poly%counter!t%plain.t%CState. x)))
   :pattern ((Poly%counter!t%plain.t%CState. x))
   :qid internal_counter__plain__CState_box_axiom_definition
   :skolemid skolem_internal_counter__plain__CState_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%plain.t%CState.)
    (= x (Poly%counter!t%plain.t%CState. (%Poly%counter!t%plain.t%CState. x)))
   )
   :pattern ((has_type x TYPE%counter!t%plain.t%CState.))
   :qid internal_counter__plain__CState_unbox_axiom_definition
   :skolemid skolem_internal_counter__plain__CState_unbox_axiom_definition
)))
(assert
 (forall ((_x! Int)) (!
   (=>
    (<= 0 _x!)
    (has_type (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState _x!))
     TYPE%counter!t%plain.t%CState.
   ))
   :pattern ((has_type (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
       _x!
      )
     ) TYPE%counter!t%plain.t%CState.
   ))
   :qid internal_counter!t__plain.t__CState./CState_constructor_definition
   :skolemid skolem_internal_counter!t__plain.t__CState./CState_constructor_definition
)))
(assert
 (forall ((x counter!t%plain.t%CState.)) (!
   (= (counter!t%plain.t%CState./CState/x x) (counter!t%plain.t%CState./CState/?x x))
   :pattern ((counter!t%plain.t%CState./CState/x x))
   :qid internal_counter!t__plain.t__CState./CState/x_accessor_definition
   :skolemid skolem_internal_counter!t__plain.t__CState./CState/x_accessor_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%plain.t%CState.)
    (<= 0 (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. x)))
   )
   :pattern ((counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. x))
    (has_type x TYPE%counter!t%plain.t%CState.)
   )
   :qid internal_counter!t__plain.t__CState./CState/x_invariant_definition
   :skolemid skolem_internal_counter!t__plain.t__CState./CState/x_invariant_definition
)))
(assert
 (forall ((x counter!t%temporal.t%AState.)) (!
   (= x (%Poly%counter!t%temporal.t%AState. (Poly%counter!t%temporal.t%AState. x)))
   :pattern ((Poly%counter!t%temporal.t%AState. x))
   :qid internal_counter__temporal__AState_box_axiom_definition
   :skolemid skolem_internal_counter__temporal__AState_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%temporal.t%AState.)
    (= x (Poly%counter!t%temporal.t%AState. (%Poly%counter!t%temporal.t%AState. x)))
   )
   :pattern ((has_type x TYPE%counter!t%temporal.t%AState.))
   :qid internal_counter__temporal__AState_unbox_axiom_definition
   :skolemid skolem_internal_counter__temporal__AState_unbox_axiom_definition
)))
(assert
 (forall ((x counter!t%temporal.t%AState.)) (!
   (= (counter!t%temporal.t%AState./AState/x x) (counter!t%temporal.t%AState./AState/?x
     x
   ))
   :pattern ((counter!t%temporal.t%AState./AState/x x))
   :qid internal_counter!t__temporal.t__AState./AState/x_accessor_definition
   :skolemid skolem_internal_counter!t__temporal.t__AState./AState/x_accessor_definition
)))
(assert
 (forall ((x counter!t%temporal.t%AState.)) (!
   (has_type (Poly%counter!t%temporal.t%AState. x) TYPE%counter!t%temporal.t%AState.)
   :pattern ((has_type (Poly%counter!t%temporal.t%AState. x) TYPE%counter!t%temporal.t%AState.))
   :qid internal_counter__temporal__AState_has_type_always_definition
   :skolemid skolem_internal_counter__temporal__AState_has_type_always_definition
)))
(assert
 (forall ((x t%tuple%0.)) (!
   (= x (%Poly%t%tuple%0. (Poly%t%tuple%0. x)))
   :pattern ((Poly%t%tuple%0. x))
   :qid internal_crate__tuple__0_box_axiom_definition
   :skolemid skolem_internal_crate__tuple__0_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%t%tuple%0.)
    (= x (Poly%t%tuple%0. (%Poly%t%tuple%0. x)))
   )
   :pattern ((has_type x TYPE%t%tuple%0.))
   :qid internal_crate__tuple__0_unbox_axiom_definition
   :skolemid skolem_internal_crate__tuple__0_unbox_axiom_definition
)))
(assert
 (forall ((x t%tuple%0.)) (!
   (has_type (Poly%t%tuple%0. x) TYPE%t%tuple%0.)
   :pattern ((has_type (Poly%t%tuple%0. x) TYPE%t%tuple%0.))
   :qid internal_crate__tuple__0_has_type_always_definition
   :skolemid skolem_internal_crate__tuple__0_has_type_always_definition
)))

;; Trait-Bounds
(assert
 (forall ((Self%&. Dcr) (Self%& Type)) (!
   true
   :pattern ((tr_bound%core!t%marker.t%Tuple. Self%&. Self%&))
   :qid internal_core__marker__Tuple_trait_type_bounds_definition
   :skolemid skolem_internal_core__marker__Tuple_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type) (Args&. Dcr) (Args& Type)) (!
   (=>
    (tr_bound%core!t%ops.t%function.t%FnOnce. Self%&. Self%& Args&. Args&)
    (and
     (sized Args&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (sized (proj%%core!t%ops.t%function.t%FnOnce./Output Self%&. Self%& Args&. Args&))
   ))
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. Self%&. Self%& Args&. Args&))
   :qid internal_core__ops__function__FnOnce_trait_type_bounds_definition
   :skolemid skolem_internal_core__ops__function__FnOnce_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type) (Args&. Dcr) (Args& Type)) (!
   (=>
    (tr_bound%core!t%ops.t%function.t%FnMut. Self%&. Self%& Args&. Args&)
    (and
     (tr_bound%core!t%ops.t%function.t%FnOnce. Self%&. Self%& Args&. Args&)
     (sized Args&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
   ))
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. Self%&. Self%& Args&. Args&))
   :qid internal_core__ops__function__FnMut_trait_type_bounds_definition
   :skolemid skolem_internal_core__ops__function__FnMut_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type) (Args&. Dcr) (Args& Type)) (!
   (=>
    (tr_bound%core!t%ops.t%function.t%Fn. Self%&. Self%& Args&. Args&)
    (and
     (tr_bound%core!t%ops.t%function.t%FnMut. Self%&. Self%& Args&. Args&)
     (sized Args&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
   ))
   :pattern ((tr_bound%core!t%ops.t%function.t%Fn. Self%&. Self%& Args&. Args&))
   :qid internal_core__ops__function__Fn_trait_type_bounds_definition
   :skolemid skolem_internal_core__ops__function__Fn_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type)) (!
   true
   :pattern ((tr_bound%core!t%alloc.t%Allocator. Self%&. Self%&))
   :qid internal_core__alloc__Allocator_trait_type_bounds_definition
   :skolemid skolem_internal_core__alloc__Allocator_trait_type_bounds_definition
)))

;; Associated-Type-Impls
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (= (proj%%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&) (proj%%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&))
   :qid internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_true_definition
   :skolemid skolem_internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_true_definition
)))
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (= (proj%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&) (proj%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&))
   :qid internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_false_definition
   :skolemid skolem_internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_false_definition
)))
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (= (proj%%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&) (proj%%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&))
   :qid internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_true_definition
   :skolemid skolem_internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_true_definition
)))
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (= (proj%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&) (proj%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&))
   :qid internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_false_definition
   :skolemid skolem_internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_false_definition
)))
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnOnce. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (= (proj%%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&. Args&)
     (proj%%core!t%ops.t%function.t%FnOnce./Output F&. F& Args&. Args&)
   ))
   :pattern ((proj%%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&.
     Args&
   ))
   :qid internal_proj____core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_true_definition
   :skolemid skolem_internal_proj____core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_true_definition
)))
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnOnce. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (= (proj%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&. Args&)
     (proj%core!t%ops.t%function.t%FnOnce./Output F&. F& Args&. Args&)
   ))
   :pattern ((proj%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_proj__core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_false_definition
   :skolemid skolem_internal_proj__core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_false_definition
)))

;; Function-Decl counter::tla_defs::Execution::head
(declare-fun counter!t%tla_defs.impl&%0.head.? (Dcr Type Poly) Poly)

;; Function-Decl counter::tla_defs::Execution::head_next
(declare-fun counter!t%tla_defs.impl&%0.head_next.? (Dcr Type Poly) Poly)

;; Function-Decl counter::tla_defs::Execution::suffix
(declare-fun counter!t%tla_defs.impl&%0.suffix.? (Dcr Type Poly Poly) counter!t%tla_defs.t%Execution.)

;; Function-Decl counter::tla_defs::TempPred::new
(declare-fun counter!t%tla_defs.impl&%1.new.? (Dcr Type Poly) counter!t%tla_defs.t%TempPred.)

;; Function-Decl counter::tla_defs::TempPred::satisfied_by
(declare-fun counter!t%tla_defs.impl&%1.satisfied_by.? (Dcr Type Poly Poly) Bool)

;; Function-Decl counter::tla_defs::TempPred::and
(declare-fun counter!t%tla_defs.impl&%1.and.? (Dcr Type Poly Poly) counter!t%tla_defs.t%TempPred.)

;; Function-Decl counter::tla_defs::always
(declare-fun counter!t%tla_defs.always.? (Dcr Type Poly) counter!t%tla_defs.t%TempPred.)

;; Function-Decl counter::tla_defs::lift_state
(declare-fun counter!t%tla_defs.lift_state.? (Dcr Type Poly) counter!t%tla_defs.t%TempPred.)

;; Function-Decl counter::tla_defs::lift_action
(declare-fun counter!t%tla_defs.lift_action.? (Dcr Type Poly) counter!t%tla_defs.t%TempPred.)

;; Function-Decl counter::plain::init
(declare-fun counter!t%plain.init.? (Poly) Bool)

;; Function-Decl counter::plain::incr
(declare-fun counter!t%plain.incr.? (Poly Poly) Bool)

;; Function-Decl counter::plain::stutter
(declare-fun counter!t%plain.stutter.? (Poly Poly) Bool)

;; Function-Decl counter::plain::next
(declare-fun counter!t%plain.next.? (Poly Poly) Bool)

;; Function-Decl counter::temporal::a_init
(declare-fun counter!t%temporal.a_init.? (Poly) Bool)

;; Function-Decl counter::temporal::a_next
(declare-fun counter!t%temporal.a_next.? (Poly Poly) Bool)

;; Function-Decl counter::temporal::a_box_next
(declare-fun counter!t%temporal.a_box_next.? (Poly Poly) Bool)

;; Function-Decl counter::temporal::a_init_pred
(declare-fun counter!t%temporal.a_init_pred.? (Poly) %%Function%%)

;; Function-Decl counter::temporal::a_next_pred
(declare-fun counter!t%temporal.a_next_pred.? (Poly) %%Function%%)

;; Function-Decl counter::temporal::c_init_pred
(declare-fun counter!t%temporal.c_init_pred.? (Poly) %%Function%%)

;; Function-Decl counter::temporal::c_next_pred
(declare-fun counter!t%temporal.c_next_pred.? (Poly) %%Function%%)

;; Function-Decl counter::temporal::a_spec
(declare-fun counter!t%temporal.a_spec.? (Poly) counter!t%tla_defs.t%TempPred.)

;; Function-Decl counter::temporal::c_spec
(declare-fun counter!t%temporal.c_spec.? (Poly) counter!t%tla_defs.t%TempPred.)

;; Function-Decl counter::temporal::rmap
(declare-fun counter!t%temporal.rmap.? (Poly) counter!t%temporal.t%AState.)

;; Function-Decl counter::temporal::map_exec
(declare-fun counter!t%temporal.map_exec.? (Poly) counter!t%tla_defs.t%Execution.)

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnOnce. $ (MUTREF F&. F&) A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. $ (MUTREF F&. F&) A&. A&))
   :qid internal_core__ops__function__impls__impl&__4_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__4_trait_impl_definition
)))

;; Broadcast vstd::function::axiom_fn_mut_call_requires
(assert
 (=>
  (fuel_bool fuel%vstd!t%function.axiom_fn_mut_call_requires.)
  (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (f! Poly) (args! Poly)) (!
    (=>
     (and
      (has_type f! (MUTREF F&. F&))
      (has_type args! Args&)
     )
     (=>
      (and
       (and
        (and
         (and
          (sized Args&.)
          (sized F&.)
         )
         (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
        )
        (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
       )
       (closure_req F& Args&. Args& (mut_ref_current% f!) args!)
      )
      (closure_req (MUTREF F&. F&) Args&. Args& f! args!)
    ))
    :pattern ((closure_req (MUTREF F&. F&) Args&. Args& f! args!))
    :qid user_vstd__function__axiom_fn_mut_call_requires_0
    :skolemid skolem_user_vstd__function__axiom_fn_mut_call_requires_0
))))

;; Broadcast vstd::function::axiom_fn_mut_call_ensures
(assert
 (=>
  (fuel_bool fuel%vstd!t%function.axiom_fn_mut_call_ensures.)
  (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (f! Poly) (args! Poly) (output!
     Poly
    )
   ) (!
    (=>
     (and
      (has_type f! (MUTREF F&. F&))
      (has_type args! Args&)
      (has_type output! (proj%core!t%ops.t%function.t%FnOnce./Output F&. F& Args&. Args&))
     )
     (=>
      (and
       (and
        (and
         (and
          (sized Args&.)
          (sized F&.)
         )
         (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
        )
        (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
       )
       (closure_ens (MUTREF F&. F&) Args&. Args& f! args! output!)
      )
      (closure_ens F& Args&. Args& (mut_ref_current% f!) args! output!)
    ))
    :pattern ((closure_ens (MUTREF F&. F&) Args&. Args& f! args! output!))
    :qid user_vstd__function__axiom_fn_mut_call_ensures_0
    :skolemid skolem_user_vstd__function__axiom_fn_mut_call_ensures_0
))))

;; Broadcast vstd::function::axiom_fn_mut_call_opens_invariants
(assert
 (=>
  (fuel_bool fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants.)
  (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (I&. Dcr) (I& Type) (f! Poly)
    (args! Poly)
   ) (!
    (=>
     (and
      (has_type f! (MUTREF F&. F&))
      (has_type args! Args&)
     )
     (=>
      (and
       (and
        (and
         (and
          (sized Args&.)
          (sized F&.)
         )
         (sized I&.)
        )
        (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
       )
       (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
      )
      (= (closure_opens_invariants (MUTREF F&. F&) Args&. Args& I&. I& f! args!) (closure_opens_invariants
        F& Args&. Args& I&. I& (mut_ref_current% f!) args!
    ))))
    :pattern ((closure_opens_invariants (MUTREF F&. F&) Args&. Args& I&. I& f! args!))
    :qid user_vstd__function__axiom_fn_mut_call_opens_invariants_0
    :skolemid skolem_user_vstd__function__axiom_fn_mut_call_opens_invariants_0
))))

;; Trait-Impl-Axiom
(assert
 (tr_bound%core!t%marker.t%Tuple. $ TYPE%t%tuple%0.)
)

;; Function-Axioms counter::tla_defs::Execution::head
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.impl&%0.head.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.impl&%0.head.)
  (forall ((T&. Dcr) (T& Type) (self! Poly)) (!
    (= (counter!t%tla_defs.impl&%0.head.? T&. T& self!) (%%apply%%0 (counter!t%tla_defs.t%Execution./Execution/nat_to_state
       (%Poly%counter!t%tla_defs.t%Execution. self!)
      ) (I 0)
    ))
    :pattern ((counter!t%tla_defs.impl&%0.head.? T&. T& self!))
    :qid internal_counter!t__tla_defs.impl&__0.head.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.impl&__0.head.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (self! Poly)) (!
   (=>
    (has_type self! (TYPE%counter!t%tla_defs.t%Execution. T&. T&))
    (has_type (counter!t%tla_defs.impl&%0.head.? T&. T& self!) T&)
   )
   :pattern ((counter!t%tla_defs.impl&%0.head.? T&. T& self!))
   :qid internal_counter!t__tla_defs.impl&__0.head.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.impl&__0.head.?_pre_post_definition
)))

;; Function-Axioms counter::tla_defs::Execution::head_next
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.impl&%0.head_next.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.impl&%0.head_next.)
  (forall ((T&. Dcr) (T& Type) (self! Poly)) (!
    (= (counter!t%tla_defs.impl&%0.head_next.? T&. T& self!) (%%apply%%0 (counter!t%tla_defs.t%Execution./Execution/nat_to_state
       (%Poly%counter!t%tla_defs.t%Execution. self!)
      ) (I 1)
    ))
    :pattern ((counter!t%tla_defs.impl&%0.head_next.? T&. T& self!))
    :qid internal_counter!t__tla_defs.impl&__0.head_next.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.impl&__0.head_next.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (self! Poly)) (!
   (=>
    (has_type self! (TYPE%counter!t%tla_defs.t%Execution. T&. T&))
    (has_type (counter!t%tla_defs.impl&%0.head_next.? T&. T& self!) T&)
   )
   :pattern ((counter!t%tla_defs.impl&%0.head_next.? T&. T& self!))
   :qid internal_counter!t__tla_defs.impl&__0.head_next.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.impl&__0.head_next.?_pre_post_definition
)))

;; Function-Axioms counter::tla_defs::Execution::suffix
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.impl&%0.suffix.)
)
(declare-fun %%lambda%%0 (Type Int %%Function%%) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 Int) (%%hole%%2 %%Function%%) (i$
    Poly
   )
  ) (!
   (=>
    (has_type i$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%0 %%hole%%0 %%hole%%1 %%hole%%2)) i$) (%%apply%%0
      %%hole%%2 (I (nClip (Add (%I i$) %%hole%%1)))
   )))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%0 %%hole%%0 %%hole%%1 %%hole%%2)) i$))
)))
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.impl&%0.suffix.)
  (forall ((T&. Dcr) (T& Type) (self! Poly) (pos! Poly)) (!
    (= (counter!t%tla_defs.impl&%0.suffix.? T&. T& self! pos!) (counter!t%tla_defs.t%Execution./Execution
      (%Poly%t%fun%1. (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. $ NAT T&. T&) (%%lambda%%0 NAT
          (%I pos!) (counter!t%tla_defs.t%Execution./Execution/nat_to_state (%Poly%counter!t%tla_defs.t%Execution.
            self!
    ))))))))
    :pattern ((counter!t%tla_defs.impl&%0.suffix.? T&. T& self! pos!))
    :qid internal_counter!t__tla_defs.impl&__0.suffix.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.impl&__0.suffix.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (self! Poly) (pos! Poly)) (!
   (=>
    (and
     (has_type self! (TYPE%counter!t%tla_defs.t%Execution. T&. T&))
     (has_type pos! NAT)
    )
    (has_type (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.?
       T&. T& self! pos!
      )
     ) (TYPE%counter!t%tla_defs.t%Execution. T&. T&)
   ))
   :pattern ((counter!t%tla_defs.impl&%0.suffix.? T&. T& self! pos!))
   :qid internal_counter!t__tla_defs.impl&__0.suffix.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.impl&__0.suffix.?_pre_post_definition
)))

;; Function-Axioms counter::tla_defs::TempPred::new
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.impl&%1.new.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.impl&%1.new.)
  (forall ((T&. Dcr) (T& Type) (pred! Poly)) (!
    (= (counter!t%tla_defs.impl&%1.new.? T&. T& pred!) (counter!t%tla_defs.t%TempPred./TempPred
      (%Poly%t%fun%1. pred!)
    ))
    :pattern ((counter!t%tla_defs.impl&%1.new.? T&. T& pred!))
    :qid internal_counter!t__tla_defs.impl&__1.new.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.impl&__1.new.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (pred! Poly)) (!
   (=>
    (has_type pred! (TYPE%t%fun%1. $ (TYPE%counter!t%tla_defs.t%Execution. T&. T&) $ BOOL))
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.impl&%1.new.? T&.
       T& pred!
      )
     ) (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)
   ))
   :pattern ((counter!t%tla_defs.impl&%1.new.? T&. T& pred!))
   :qid internal_counter!t__tla_defs.impl&__1.new.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.impl&__1.new.?_pre_post_definition
)))

;; Function-Axioms counter::tla_defs::TempPred::satisfied_by
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.impl&%1.satisfied_by.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.impl&%1.satisfied_by.)
  (forall ((T&. Dcr) (T& Type) (self! Poly) (execution! Poly)) (!
    (= (counter!t%tla_defs.impl&%1.satisfied_by.? T&. T& self! execution!) (%B (%%apply%%0
       (counter!t%tla_defs.t%TempPred./TempPred/pred (%Poly%counter!t%tla_defs.t%TempPred.
         self!
        )
       ) execution!
    )))
    :pattern ((counter!t%tla_defs.impl&%1.satisfied_by.? T&. T& self! execution!))
    :qid internal_counter!t__tla_defs.impl&__1.satisfied_by.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.impl&__1.satisfied_by.?_definition
))))

;; Function-Axioms counter::tla_defs::TempPred::and
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.impl&%1.and.)
)
(declare-fun %%lambda%%1 (Type Dcr Type Poly Dcr Type Poly) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 Dcr) (%%hole%%2 Type) (%%hole%%3 Poly)
   (%%hole%%4 Dcr) (%%hole%%5 Type) (%%hole%%6 Poly) (ex$ Poly)
  ) (!
   (=>
    (has_type ex$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%1 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3 %%hole%%4
        %%hole%%5 %%hole%%6
       )
      ) ex$
     ) (B (and
       (counter!t%tla_defs.impl&%1.satisfied_by.? %%hole%%1 %%hole%%2 %%hole%%3 ex$)
       (counter!t%tla_defs.impl&%1.satisfied_by.? %%hole%%4 %%hole%%5 %%hole%%6 ex$)
   ))))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%1 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3
       %%hole%%4 %%hole%%5 %%hole%%6
      )
     ) ex$
)))))
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.impl&%1.and.)
  (forall ((T&. Dcr) (T& Type) (self! Poly) (other! Poly)) (!
    (= (counter!t%tla_defs.impl&%1.and.? T&. T& self! other!) (counter!t%tla_defs.impl&%1.new.?
      T&. T& (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. $ (TYPE%counter!t%tla_defs.t%Execution.
          T&. T&
         ) $ BOOL
        ) (%%lambda%%1 (TYPE%counter!t%tla_defs.t%Execution. T&. T&) T&. T& self! T&. T& other!)
    ))))
    :pattern ((counter!t%tla_defs.impl&%1.and.? T&. T& self! other!))
    :qid internal_counter!t__tla_defs.impl&__1.and.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.impl&__1.and.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (self! Poly) (other! Poly)) (!
   (=>
    (and
     (has_type self! (TYPE%counter!t%tla_defs.t%TempPred. T&. T&))
     (has_type other! (TYPE%counter!t%tla_defs.t%TempPred. T&. T&))
    )
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.impl&%1.and.? T&.
       T& self! other!
      )
     ) (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)
   ))
   :pattern ((counter!t%tla_defs.impl&%1.and.? T&. T& self! other!))
   :qid internal_counter!t__tla_defs.impl&__1.and.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.impl&__1.and.?_pre_post_definition
)))

;; Function-Axioms counter::tla_defs::always
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.always.)
)
(declare-fun %%lambda%%2 (Type Dcr Type Dcr Type Poly Type Dcr Type Dcr Type Poly)
 %%Function%%
)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 Dcr) (%%hole%%2 Type) (%%hole%%3 Dcr)
   (%%hole%%4 Type) (%%hole%%5 Poly) (%%hole%%6 Type) (%%hole%%7 Dcr) (%%hole%%8 Type)
   (%%hole%%9 Dcr) (%%hole%%10 Type) (%%hole%%11 Poly) (ex$ Poly)
  ) (!
   (=>
    (has_type ex$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%2 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3 %%hole%%4
        %%hole%%5 %%hole%%6 %%hole%%7 %%hole%%8 %%hole%%9 %%hole%%10 %%hole%%11
       )
      ) ex$
     ) (B (forall ((i$ Poly)) (!
        (=>
         (has_type i$ %%hole%%6)
         (counter!t%tla_defs.impl&%1.satisfied_by.? %%hole%%9 %%hole%%10 %%hole%%11 (Poly%counter!t%tla_defs.t%Execution.
           (counter!t%tla_defs.impl&%0.suffix.? %%hole%%7 %%hole%%8 ex$ i$)
        )))
        :pattern ((counter!t%tla_defs.impl&%1.satisfied_by.? %%hole%%3 %%hole%%4 %%hole%%5
          (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.? %%hole%%1
            %%hole%%2 ex$ i$
        ))))
        :qid user_counter__tla_defs__always_0
        :skolemid skolem_user_counter__tla_defs__always_0
   )))))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%2 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3
       %%hole%%4 %%hole%%5 %%hole%%6 %%hole%%7 %%hole%%8 %%hole%%9 %%hole%%10 %%hole%%11
      )
     ) ex$
)))))
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.always.)
  (forall ((T&. Dcr) (T& Type) (temp_pred! Poly)) (!
    (= (counter!t%tla_defs.always.? T&. T& temp_pred!) (counter!t%tla_defs.impl&%1.new.?
      T&. T& (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. $ (TYPE%counter!t%tla_defs.t%Execution.
          T&. T&
         ) $ BOOL
        ) (%%lambda%%2 (TYPE%counter!t%tla_defs.t%Execution. T&. T&) T&. T& T&. T& temp_pred!
         NAT T&. T& T&. T& temp_pred!
    )))))
    :pattern ((counter!t%tla_defs.always.? T&. T& temp_pred!))
    :qid internal_counter!t__tla_defs.always.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.always.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (temp_pred! Poly)) (!
   (=>
    (has_type temp_pred! (TYPE%counter!t%tla_defs.t%TempPred. T&. T&))
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.always.? T&. T& temp_pred!))
     (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)
   ))
   :pattern ((counter!t%tla_defs.always.? T&. T& temp_pred!))
   :qid internal_counter!t__tla_defs.always.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.always.?_pre_post_definition
)))

;; Function-Axioms counter::tla_defs::lift_state
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.lift_state.)
)
(declare-fun %%lambda%%3 (Type Dcr Type %%Function%%) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 Dcr) (%%hole%%2 Type) (%%hole%%3 %%Function%%)
   (ex$ Poly)
  ) (!
   (=>
    (has_type ex$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%3 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3))
      ex$
     ) (%%apply%%0 %%hole%%3 (counter!t%tla_defs.impl&%0.head.? %%hole%%1 %%hole%%2 ex$))
   ))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%3 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3))
     ex$
)))))
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.lift_state.)
  (forall ((T&. Dcr) (T& Type) (state_pred! Poly)) (!
    (= (counter!t%tla_defs.lift_state.? T&. T& state_pred!) (counter!t%tla_defs.impl&%1.new.?
      T&. T& (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. $ (TYPE%counter!t%tla_defs.t%Execution.
          T&. T&
         ) $ BOOL
        ) (%%lambda%%3 (TYPE%counter!t%tla_defs.t%Execution. T&. T&) T&. T& (%Poly%t%fun%1.
          state_pred!
    ))))))
    :pattern ((counter!t%tla_defs.lift_state.? T&. T& state_pred!))
    :qid internal_counter!t__tla_defs.lift_state.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.lift_state.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (state_pred! Poly)) (!
   (=>
    (has_type state_pred! (TYPE%t%fun%1. T&. T& $ BOOL))
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_state.? T&.
       T& state_pred!
      )
     ) (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)
   ))
   :pattern ((counter!t%tla_defs.lift_state.? T&. T& state_pred!))
   :qid internal_counter!t__tla_defs.lift_state.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.lift_state.?_pre_post_definition
)))

;; Function-Axioms counter::tla_defs::lift_action
(assert
 (fuel_bool_default fuel%counter!t%tla_defs.lift_action.)
)
(declare-fun %%lambda%%4 (Type Dcr Type Dcr Type %%Function%%) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 Dcr) (%%hole%%2 Type) (%%hole%%3 Dcr)
   (%%hole%%4 Type) (%%hole%%5 %%Function%%) (ex$ Poly)
  ) (!
   (=>
    (has_type ex$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%4 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3 %%hole%%4
        %%hole%%5
       )
      ) ex$
     ) (%%apply%%1 %%hole%%5 (counter!t%tla_defs.impl&%0.head.? %%hole%%1 %%hole%%2 ex$)
      (counter!t%tla_defs.impl&%0.head_next.? %%hole%%3 %%hole%%4 ex$)
   )))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%4 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3
       %%hole%%4 %%hole%%5
      )
     ) ex$
)))))
(assert
 (=>
  (fuel_bool fuel%counter!t%tla_defs.lift_action.)
  (forall ((T&. Dcr) (T& Type) (action_pred! Poly)) (!
    (= (counter!t%tla_defs.lift_action.? T&. T& action_pred!) (counter!t%tla_defs.impl&%1.new.?
      T&. T& (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. $ (TYPE%counter!t%tla_defs.t%Execution.
          T&. T&
         ) $ BOOL
        ) (%%lambda%%4 (TYPE%counter!t%tla_defs.t%Execution. T&. T&) T&. T& T&. T& (%Poly%t%fun%2.
          action_pred!
    ))))))
    :pattern ((counter!t%tla_defs.lift_action.? T&. T& action_pred!))
    :qid internal_counter!t__tla_defs.lift_action.?_definition
    :skolemid skolem_internal_counter!t__tla_defs.lift_action.?_definition
))))
(assert
 (forall ((T&. Dcr) (T& Type) (action_pred! Poly)) (!
   (=>
    (has_type action_pred! (TYPE%t%fun%2. T&. T& T&. T& $ BOOL))
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_action.? T&.
       T& action_pred!
      )
     ) (TYPE%counter!t%tla_defs.t%TempPred. T&. T&)
   ))
   :pattern ((counter!t%tla_defs.lift_action.? T&. T& action_pred!))
   :qid internal_counter!t__tla_defs.lift_action.?_pre_post_definition
   :skolemid skolem_internal_counter!t__tla_defs.lift_action.?_pre_post_definition
)))

;; Function-Axioms counter::plain::init
(assert
 (fuel_bool_default fuel%counter!t%plain.init.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.init.)
  (forall ((s! Poly)) (!
    (= (counter!t%plain.init.? s!) (= (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState.
        s!
       )
      ) 0
    ))
    :pattern ((counter!t%plain.init.? s!))
    :qid internal_counter!t__plain.init.?_definition
    :skolemid skolem_internal_counter!t__plain.init.?_definition
))))

;; Function-Axioms counter::plain::incr
(assert
 (fuel_bool_default fuel%counter!t%plain.incr.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.incr.)
  (forall ((s! Poly) (t! Poly)) (!
    (= (counter!t%plain.incr.? s! t!) (= (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState.
        t!
       )
      ) (nClip (Add (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. s!))
        1
    ))))
    :pattern ((counter!t%plain.incr.? s! t!))
    :qid internal_counter!t__plain.incr.?_definition
    :skolemid skolem_internal_counter!t__plain.incr.?_definition
))))

;; Function-Axioms counter::plain::stutter
(assert
 (fuel_bool_default fuel%counter!t%plain.stutter.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.stutter.)
  (forall ((s! Poly) (t! Poly)) (!
    (= (counter!t%plain.stutter.? s! t!) (= t! s!))
    :pattern ((counter!t%plain.stutter.? s! t!))
    :qid internal_counter!t__plain.stutter.?_definition
    :skolemid skolem_internal_counter!t__plain.stutter.?_definition
))))

;; Function-Axioms counter::plain::next
(assert
 (fuel_bool_default fuel%counter!t%plain.next.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.next.)
  (forall ((s! Poly) (t! Poly)) (!
    (= (counter!t%plain.next.? s! t!) (or
      (counter!t%plain.incr.? s! t!)
      (counter!t%plain.stutter.? s! t!)
    ))
    :pattern ((counter!t%plain.next.? s! t!))
    :qid internal_counter!t__plain.next.?_definition
    :skolemid skolem_internal_counter!t__plain.next.?_definition
))))

;; Function-Axioms counter::temporal::a_init
(assert
 (fuel_bool_default fuel%counter!t%temporal.a_init.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.a_init.)
  (forall ((a! Poly)) (!
    (= (counter!t%temporal.a_init.? a!) (= (counter!t%temporal.t%AState./AState/x (%Poly%counter!t%temporal.t%AState.
        a!
       )
      ) 0
    ))
    :pattern ((counter!t%temporal.a_init.? a!))
    :qid internal_counter!t__temporal.a_init.?_definition
    :skolemid skolem_internal_counter!t__temporal.a_init.?_definition
))))

;; Function-Axioms counter::temporal::a_next
(assert
 (fuel_bool_default fuel%counter!t%temporal.a_next.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.a_next.)
  (forall ((a! Poly) (b! Poly)) (!
    (= (counter!t%temporal.a_next.? a! b!) (= (counter!t%temporal.t%AState./AState/x (%Poly%counter!t%temporal.t%AState.
        b!
       )
      ) (Add (counter!t%temporal.t%AState./AState/x (%Poly%counter!t%temporal.t%AState. a!))
       1
    )))
    :pattern ((counter!t%temporal.a_next.? a! b!))
    :qid internal_counter!t__temporal.a_next.?_definition
    :skolemid skolem_internal_counter!t__temporal.a_next.?_definition
))))

;; Function-Axioms counter::temporal::a_box_next
(assert
 (fuel_bool_default fuel%counter!t%temporal.a_box_next.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.a_box_next.)
  (forall ((a! Poly) (b! Poly)) (!
    (= (counter!t%temporal.a_box_next.? a! b!) (or
      (counter!t%temporal.a_next.? a! b!)
      (= (counter!t%temporal.t%AState./AState/x (%Poly%counter!t%temporal.t%AState. b!))
       (counter!t%temporal.t%AState./AState/x (%Poly%counter!t%temporal.t%AState. a!))
    )))
    :pattern ((counter!t%temporal.a_box_next.? a! b!))
    :qid internal_counter!t__temporal.a_box_next.?_definition
    :skolemid skolem_internal_counter!t__temporal.a_box_next.?_definition
))))

;; Function-Axioms counter::temporal::a_init_pred
(assert
 (fuel_bool_default fuel%counter!t%temporal.a_init_pred.)
)
(declare-fun %%lambda%%5 (Type) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (a$ Poly)) (!
   (=>
    (has_type a$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%5 %%hole%%0)) a$) (B (counter!t%temporal.a_init.?
       a$
   ))))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%5 %%hole%%0)) a$))
)))
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.a_init_pred.)
  (forall ((no%param Poly)) (!
    (= (counter!t%temporal.a_init_pred.? no%param) (mk_fun (TYPE%t%fun%1. $ TYPE%counter!t%temporal.t%AState.
       $ BOOL
      ) (%%lambda%%5 TYPE%counter!t%temporal.t%AState.)
    ))
    :pattern ((counter!t%temporal.a_init_pred.? no%param))
    :qid internal_counter!t__temporal.a_init_pred.?_definition
    :skolemid skolem_internal_counter!t__temporal.a_init_pred.?_definition
))))
(assert
 (forall ((no%param Poly)) (!
   (=>
    (has_type no%param INT)
    (has_type (Poly%t%fun%1. (counter!t%temporal.a_init_pred.? no%param)) (TYPE%t%fun%1.
      $ TYPE%counter!t%temporal.t%AState. $ BOOL
   )))
   :pattern ((counter!t%temporal.a_init_pred.? no%param))
   :qid internal_counter!t__temporal.a_init_pred.?_pre_post_definition
   :skolemid skolem_internal_counter!t__temporal.a_init_pred.?_pre_post_definition
)))

;; Function-Axioms counter::temporal::a_next_pred
(assert
 (fuel_bool_default fuel%counter!t%temporal.a_next_pred.)
)
(declare-fun %%lambda%%6 (Type Type) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 Type) (a$ Poly) (b$ Poly)) (!
   (=>
    (and
     (has_type a$ %%hole%%0)
     (has_type b$ %%hole%%1)
    )
    (= (%%apply%%1 (mk_fun %%x%% (%%lambda%%6 %%hole%%0 %%hole%%1)) a$ b$) (B (counter!t%temporal.a_box_next.?
       a$ b$
   ))))
   :pattern ((%%apply%%1 (mk_fun %%x%% (%%lambda%%6 %%hole%%0 %%hole%%1)) a$ b$))
)))
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.a_next_pred.)
  (forall ((no%param Poly)) (!
    (= (counter!t%temporal.a_next_pred.? no%param) (mk_fun (TYPE%t%fun%2. $ TYPE%counter!t%temporal.t%AState.
       $ TYPE%counter!t%temporal.t%AState. $ BOOL
      ) (%%lambda%%6 TYPE%counter!t%temporal.t%AState. TYPE%counter!t%temporal.t%AState.)
    ))
    :pattern ((counter!t%temporal.a_next_pred.? no%param))
    :qid internal_counter!t__temporal.a_next_pred.?_definition
    :skolemid skolem_internal_counter!t__temporal.a_next_pred.?_definition
))))
(assert
 (forall ((no%param Poly)) (!
   (=>
    (has_type no%param INT)
    (has_type (Poly%t%fun%2. (counter!t%temporal.a_next_pred.? no%param)) (TYPE%t%fun%2.
      $ TYPE%counter!t%temporal.t%AState. $ TYPE%counter!t%temporal.t%AState. $ BOOL
   )))
   :pattern ((counter!t%temporal.a_next_pred.? no%param))
   :qid internal_counter!t__temporal.a_next_pred.?_pre_post_definition
   :skolemid skolem_internal_counter!t__temporal.a_next_pred.?_pre_post_definition
)))

;; Function-Axioms counter::temporal::c_init_pred
(assert
 (fuel_bool_default fuel%counter!t%temporal.c_init_pred.)
)
(declare-fun %%lambda%%7 (Type) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (s$ Poly)) (!
   (=>
    (has_type s$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%7 %%hole%%0)) s$) (B (counter!t%plain.init.?
       s$
   ))))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%7 %%hole%%0)) s$))
)))
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.c_init_pred.)
  (forall ((no%param Poly)) (!
    (= (counter!t%temporal.c_init_pred.? no%param) (mk_fun (TYPE%t%fun%1. $ TYPE%counter!t%plain.t%CState.
       $ BOOL
      ) (%%lambda%%7 TYPE%counter!t%plain.t%CState.)
    ))
    :pattern ((counter!t%temporal.c_init_pred.? no%param))
    :qid internal_counter!t__temporal.c_init_pred.?_definition
    :skolemid skolem_internal_counter!t__temporal.c_init_pred.?_definition
))))
(assert
 (forall ((no%param Poly)) (!
   (=>
    (has_type no%param INT)
    (has_type (Poly%t%fun%1. (counter!t%temporal.c_init_pred.? no%param)) (TYPE%t%fun%1.
      $ TYPE%counter!t%plain.t%CState. $ BOOL
   )))
   :pattern ((counter!t%temporal.c_init_pred.? no%param))
   :qid internal_counter!t__temporal.c_init_pred.?_pre_post_definition
   :skolemid skolem_internal_counter!t__temporal.c_init_pred.?_pre_post_definition
)))

;; Function-Axioms counter::temporal::c_next_pred
(assert
 (fuel_bool_default fuel%counter!t%temporal.c_next_pred.)
)
(declare-fun %%lambda%%8 (Type Type) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 Type) (s$ Poly) (t$ Poly)) (!
   (=>
    (and
     (has_type s$ %%hole%%0)
     (has_type t$ %%hole%%1)
    )
    (= (%%apply%%1 (mk_fun %%x%% (%%lambda%%8 %%hole%%0 %%hole%%1)) s$ t$) (B (counter!t%plain.next.?
       s$ t$
   ))))
   :pattern ((%%apply%%1 (mk_fun %%x%% (%%lambda%%8 %%hole%%0 %%hole%%1)) s$ t$))
)))
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.c_next_pred.)
  (forall ((no%param Poly)) (!
    (= (counter!t%temporal.c_next_pred.? no%param) (mk_fun (TYPE%t%fun%2. $ TYPE%counter!t%plain.t%CState.
       $ TYPE%counter!t%plain.t%CState. $ BOOL
      ) (%%lambda%%8 TYPE%counter!t%plain.t%CState. TYPE%counter!t%plain.t%CState.)
    ))
    :pattern ((counter!t%temporal.c_next_pred.? no%param))
    :qid internal_counter!t__temporal.c_next_pred.?_definition
    :skolemid skolem_internal_counter!t__temporal.c_next_pred.?_definition
))))
(assert
 (forall ((no%param Poly)) (!
   (=>
    (has_type no%param INT)
    (has_type (Poly%t%fun%2. (counter!t%temporal.c_next_pred.? no%param)) (TYPE%t%fun%2.
      $ TYPE%counter!t%plain.t%CState. $ TYPE%counter!t%plain.t%CState. $ BOOL
   )))
   :pattern ((counter!t%temporal.c_next_pred.? no%param))
   :qid internal_counter!t__temporal.c_next_pred.?_pre_post_definition
   :skolemid skolem_internal_counter!t__temporal.c_next_pred.?_pre_post_definition
)))

;; Function-Axioms counter::temporal::a_spec
(assert
 (fuel_bool_default fuel%counter!t%temporal.a_spec.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.a_spec.)
  (forall ((no%param Poly)) (!
    (= (counter!t%temporal.a_spec.? no%param) (counter!t%tla_defs.impl&%1.and.? $ TYPE%counter!t%temporal.t%AState.
      (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_state.? $ TYPE%counter!t%temporal.t%AState.
        (Poly%t%fun%1. (counter!t%temporal.a_init_pred.? (I 0)))
       )
      ) (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.always.? $ TYPE%counter!t%temporal.t%AState.
        (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_action.? $ TYPE%counter!t%temporal.t%AState.
          (Poly%t%fun%2. (counter!t%temporal.a_next_pred.? (I 0)))
    ))))))
    :pattern ((counter!t%temporal.a_spec.? no%param))
    :qid internal_counter!t__temporal.a_spec.?_definition
    :skolemid skolem_internal_counter!t__temporal.a_spec.?_definition
))))
(assert
 (forall ((no%param Poly)) (!
   (=>
    (has_type no%param INT)
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%temporal.a_spec.? no%param))
     (TYPE%counter!t%tla_defs.t%TempPred. $ TYPE%counter!t%temporal.t%AState.)
   ))
   :pattern ((counter!t%temporal.a_spec.? no%param))
   :qid internal_counter!t__temporal.a_spec.?_pre_post_definition
   :skolemid skolem_internal_counter!t__temporal.a_spec.?_pre_post_definition
)))

;; Function-Axioms counter::temporal::c_spec
(assert
 (fuel_bool_default fuel%counter!t%temporal.c_spec.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.c_spec.)
  (forall ((no%param Poly)) (!
    (= (counter!t%temporal.c_spec.? no%param) (counter!t%tla_defs.impl&%1.and.? $ TYPE%counter!t%plain.t%CState.
      (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_state.? $ TYPE%counter!t%plain.t%CState.
        (Poly%t%fun%1. (counter!t%temporal.c_init_pred.? (I 0)))
       )
      ) (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.always.? $ TYPE%counter!t%plain.t%CState.
        (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_action.? $ TYPE%counter!t%plain.t%CState.
          (Poly%t%fun%2. (counter!t%temporal.c_next_pred.? (I 0)))
    ))))))
    :pattern ((counter!t%temporal.c_spec.? no%param))
    :qid internal_counter!t__temporal.c_spec.?_definition
    :skolemid skolem_internal_counter!t__temporal.c_spec.?_definition
))))
(assert
 (forall ((no%param Poly)) (!
   (=>
    (has_type no%param INT)
    (has_type (Poly%counter!t%tla_defs.t%TempPred. (counter!t%temporal.c_spec.? no%param))
     (TYPE%counter!t%tla_defs.t%TempPred. $ TYPE%counter!t%plain.t%CState.)
   ))
   :pattern ((counter!t%temporal.c_spec.? no%param))
   :qid internal_counter!t__temporal.c_spec.?_pre_post_definition
   :skolemid skolem_internal_counter!t__temporal.c_spec.?_pre_post_definition
)))

;; Function-Axioms counter::temporal::rmap
(assert
 (fuel_bool_default fuel%counter!t%temporal.rmap.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.rmap.)
  (forall ((s! Poly)) (!
    (= (counter!t%temporal.rmap.? s!) (counter!t%temporal.t%AState./AState (%I (I (counter!t%plain.t%CState./CState/x
         (%Poly%counter!t%plain.t%CState. s!)
    )))))
    :pattern ((counter!t%temporal.rmap.? s!))
    :qid internal_counter!t__temporal.rmap.?_definition
    :skolemid skolem_internal_counter!t__temporal.rmap.?_definition
))))

;; Function-Axioms counter::temporal::map_exec
(assert
 (fuel_bool_default fuel%counter!t%temporal.map_exec.)
)
(declare-fun %%lambda%%9 (Type %%Function%%) %%Function%%)
(assert
 (forall ((%%x%% Type) (%%hole%%0 Type) (%%hole%%1 %%Function%%) (i$ Poly)) (!
   (=>
    (has_type i$ %%hole%%0)
    (= (%%apply%%0 (mk_fun %%x%% (%%lambda%%9 %%hole%%0 %%hole%%1)) i$) (Poly%counter!t%temporal.t%AState.
      (counter!t%temporal.rmap.? (%%apply%%0 %%hole%%1 i$))
   )))
   :pattern ((%%apply%%0 (mk_fun %%x%% (%%lambda%%9 %%hole%%0 %%hole%%1)) i$))
)))
(assert
 (=>
  (fuel_bool fuel%counter!t%temporal.map_exec.)
  (forall ((ex! Poly)) (!
    (= (counter!t%temporal.map_exec.? ex!) (counter!t%tla_defs.t%Execution./Execution (
       %Poly%t%fun%1. (Poly%t%fun%1. (mk_fun (TYPE%t%fun%1. $ NAT $ TYPE%counter!t%temporal.t%AState.)
         (%%lambda%%9 NAT (counter!t%tla_defs.t%Execution./Execution/nat_to_state (%Poly%counter!t%tla_defs.t%Execution.
            ex!
    ))))))))
    :pattern ((counter!t%temporal.map_exec.? ex!))
    :qid internal_counter!t__temporal.map_exec.?_definition
    :skolemid skolem_internal_counter!t__temporal.map_exec.?_definition
))))
(assert
 (forall ((ex! Poly)) (!
   (=>
    (has_type ex! (TYPE%counter!t%tla_defs.t%Execution. $ TYPE%counter!t%plain.t%CState.))
    (has_type (Poly%counter!t%tla_defs.t%Execution. (counter!t%temporal.map_exec.? ex!))
     (TYPE%counter!t%tla_defs.t%Execution. $ TYPE%counter!t%temporal.t%AState.)
   ))
   :pattern ((counter!t%temporal.map_exec.? ex!))
   :qid internal_counter!t__temporal.map_exec.?_pre_post_definition
   :skolemid skolem_internal_counter!t__temporal.map_exec.?_pre_post_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnOnce. (REF F&.) F& A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. (REF F&.) F& A&. A&))
   :qid internal_core__ops__function__impls__impl&__2_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__2_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnMut. (REF F&.) F& A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. (REF F&.) F& A&. A&))
   :qid internal_core__ops__function__impls__impl&__1_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__1_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%Fn. (REF F&.) F& A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%Fn. (REF F&.) F& A&. A&))
   :qid internal_core__ops__function__impls__impl&__0_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__0_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnOnce. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnOnce. (BOX A&. A& F&.) F& Args&. Args&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_alloc__boxed__impl&__31_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__31_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnMut. (BOX A&. A& F&.) F& Args&. Args&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_alloc__boxed__impl&__32_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__32_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%Fn. (BOX A&. A& F&.) F& Args&. Args&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%Fn. (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_alloc__boxed__impl&__33_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__33_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnMut. $ (MUTREF F&. F&) A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. $ (MUTREF F&. F&) A&. A&))
   :qid internal_core__ops__function__impls__impl&__3_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__3_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type)) (!
   (=>
    (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    (tr_bound%core!t%alloc.t%Allocator. (REF A&.) A&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (REF A&.) A&))
   :qid internal_core__alloc__impl&__2_trait_impl_definition
   :skolemid skolem_internal_core__alloc__impl&__2_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type)) (!
   (=>
    (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    (tr_bound%core!t%alloc.t%Allocator. $ (MUTREF A&. A&))
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. $ (MUTREF A&. A&)))
   :qid internal_core__alloc__impl&__3_trait_impl_definition
   :skolemid skolem_internal_core__alloc__impl&__3_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((T&. Dcr) (T& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%alloc.t%Allocator. T&. T&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%alloc.t%Allocator. (BOX A&. A& T&.) T&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (BOX A&. A& T&.) T&))
   :qid internal_alloc__boxed__impl&__49_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__49_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((T&. Dcr) (T& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%alloc.t%Allocator. T&. T&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%alloc.t%Allocator. (RC A&. A& T&.) T&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (RC A&. A& T&.) T&))
   :qid internal_alloc__rc__impl&__115_trait_impl_definition
   :skolemid skolem_internal_alloc__rc__impl&__115_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((T&. Dcr) (T& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%alloc.t%Allocator. T&. T&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%alloc.t%Allocator. (ARC A&. A& T&.) T&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (ARC A&. A& T&.) T&))
   :qid internal_alloc__sync__impl&__117_trait_impl_definition
   :skolemid skolem_internal_alloc__sync__impl&__117_trait_impl_definition
)))

;; Function-Specs counter::temporal::refinement
(declare-fun req%counter!t%temporal.refinement. (counter!t%tla_defs.t%Execution.)
 Bool
)
(declare-const %%global_location_label%%0 Bool)
(assert
 (forall ((ex! counter!t%tla_defs.t%Execution.)) (!
   (= (req%counter!t%temporal.refinement. ex!) (=>
     %%global_location_label%%0
     (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%plain.t%CState. (Poly%counter!t%tla_defs.t%TempPred.
       (counter!t%temporal.c_spec.? (I 0))
      ) (Poly%counter!t%tla_defs.t%Execution. ex!)
   )))
   :pattern ((req%counter!t%temporal.refinement. ex!))
   :qid internal_req__counter!t__temporal.refinement._definition
   :skolemid skolem_internal_req__counter!t__temporal.refinement._definition
)))
(declare-fun ens%counter!t%temporal.refinement. (counter!t%tla_defs.t%Execution.)
 Bool
)
(assert
 (forall ((ex! counter!t%tla_defs.t%Execution.)) (!
   (= (ens%counter!t%temporal.refinement. ex!) (counter!t%tla_defs.impl&%1.satisfied_by.?
     $ TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%TempPred. (counter!t%temporal.a_spec.?
       (I 0)
      )
     ) (Poly%counter!t%tla_defs.t%Execution. (counter!t%temporal.map_exec.? (Poly%counter!t%tla_defs.t%Execution.
        ex!
   )))))
   :pattern ((ens%counter!t%temporal.refinement. ex!))
   :qid internal_ens__counter!t__temporal.refinement._definition
   :skolemid skolem_internal_ens__counter!t__temporal.refinement._definition
)))

;; Function-Def counter::temporal::refinement
;; counter.rs:173:5: 173:51 (#0)
(push)
 (get-info :all-statistics)
 (declare-const ex! counter!t%tla_defs.t%Execution.)
 (declare-const tmp%1 Bool)
 (declare-const i@ Poly)
 (declare-const tmp%2 Bool)
 (declare-const tmp%3 Bool)
 (declare-const tmp%4 Bool)
 (declare-const aex@ counter!t%tla_defs.t%Execution.)
 (assert
  fuel_defaults
 )
 (assert
  (has_type (Poly%counter!t%tla_defs.t%Execution. ex!) (TYPE%counter!t%tla_defs.t%Execution.
    $ TYPE%counter!t%plain.t%CState.
 )))
 (assert
  (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%plain.t%CState. (Poly%counter!t%tla_defs.t%TempPred.
    (counter!t%temporal.c_spec.? (I 0))
   ) (Poly%counter!t%tla_defs.t%Execution. ex!)
 ))
 ;; assertion failed
 (declare-const %%location_label%%0 Bool)
 ;; assertion failed
 (declare-const %%location_label%%1 Bool)
 ;; assertion failed
 (declare-const %%location_label%%2 Bool)
 ;; assertion failed
 (declare-const %%location_label%%3 Bool)
 ;; assertion failed
 (declare-const %%location_label%%4 Bool)
 ;; postcondition not satisfied
 (declare-const %%location_label%%5 Bool)
 (assert
  (not (=>
    (= aex@ (counter!t%temporal.map_exec.? (Poly%counter!t%tla_defs.t%Execution. ex!)))
    (=>
     (= tmp%1 (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%temporal.t%AState.
       (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_state.? $ TYPE%counter!t%temporal.t%AState.
         (Poly%t%fun%1. (counter!t%temporal.a_init_pred.? (I 0)))
        )
       ) (Poly%counter!t%tla_defs.t%Execution. aex@)
     ))
     (and
      (=>
       %%location_label%%0
       tmp%1
      )
      (=>
       tmp%1
       (and
        (=>
         (has_type i@ NAT)
         (=>
          (= tmp%2 (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%plain.t%CState.
            (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_action.? $ TYPE%counter!t%plain.t%CState.
              (Poly%t%fun%2. (counter!t%temporal.c_next_pred.? (I 0)))
             )
            ) (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.? $ TYPE%counter!t%plain.t%CState.
              (Poly%counter!t%tla_defs.t%Execution. ex!) i@
          ))))
          (and
           (=>
            %%location_label%%1
            tmp%2
           )
           (=>
            tmp%2
            (=>
             (= tmp%3 (= (%Poly%counter!t%temporal.t%AState. (counter!t%tla_defs.impl&%0.head.? $
                 TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.?
                   $ TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%Execution. aex@) i@
                )))
               ) (counter!t%temporal.rmap.? (counter!t%tla_defs.impl&%0.head.? $ TYPE%counter!t%plain.t%CState.
                 (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.? $ TYPE%counter!t%plain.t%CState.
                   (Poly%counter!t%tla_defs.t%Execution. ex!) i@
             ))))))
             (and
              (=>
               %%location_label%%2
               tmp%3
              )
              (=>
               tmp%3
               (=>
                (= tmp%4 (= (%Poly%counter!t%temporal.t%AState. (counter!t%tla_defs.impl&%0.head_next.?
                    $ TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.?
                      $ TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%Execution. aex@) i@
                   )))
                  ) (counter!t%temporal.rmap.? (counter!t%tla_defs.impl&%0.head_next.? $ TYPE%counter!t%plain.t%CState.
                    (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.? $ TYPE%counter!t%plain.t%CState.
                      (Poly%counter!t%tla_defs.t%Execution. ex!) i@
                ))))))
                (and
                 (=>
                  %%location_label%%3
                  tmp%4
                 )
                 (=>
                  tmp%4
                  (=>
                   %%location_label%%4
                   (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%TempPred.
                     (counter!t%tla_defs.lift_action.? $ TYPE%counter!t%temporal.t%AState. (Poly%t%fun%2.
                       (counter!t%temporal.a_next_pred.? (I 0))
                     ))
                    ) (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.? $ TYPE%counter!t%temporal.t%AState.
                      (Poly%counter!t%tla_defs.t%Execution. aex@) i@
        ))))))))))))))
        (=>
         (forall ((i$ Poly)) (!
           (=>
            (has_type i$ NAT)
            (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%TempPred.
              (counter!t%tla_defs.lift_action.? $ TYPE%counter!t%temporal.t%AState. (Poly%t%fun%2.
                (counter!t%temporal.a_next_pred.? (I 0))
              ))
             ) (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.? $ TYPE%counter!t%temporal.t%AState.
               (Poly%counter!t%tla_defs.t%Execution. aex@) i$
           ))))
           :pattern ((counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%temporal.t%AState.
             (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_action.? $ TYPE%counter!t%temporal.t%AState.
               (Poly%t%fun%2. (counter!t%temporal.a_next_pred.? (I 0)))
              )
             ) (Poly%counter!t%tla_defs.t%Execution. (counter!t%tla_defs.impl&%0.suffix.? $ TYPE%counter!t%temporal.t%AState.
               (Poly%counter!t%tla_defs.t%Execution. aex@) i$
           ))))
           :qid user_counter__temporal__refinement_0
           :skolemid skolem_user_counter__temporal__refinement_0
         ))
         (=>
          %%location_label%%5
          (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%temporal.t%AState. (Poly%counter!t%tla_defs.t%TempPred.
            (counter!t%temporal.a_spec.? (I 0))
           ) (Poly%counter!t%tla_defs.t%Execution. (counter!t%temporal.map_exec.? (Poly%counter!t%tla_defs.t%Execution.
              ex!
 )))))))))))))
 (get-info :all-statistics)
 (get-info :version)
 (set-option :rlimit 30000000)
 (check-sat)
 (set-option :rlimit 0)
 (get-info :all-statistics)
(pop)
