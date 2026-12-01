/* Abstract machine instructions.  The first word packs op | a<<8 | b<<24 | c<<40. */
#ifndef OPS_H
#define OPS_H
#define OPS(X) \
  X(NOP, 0) X(GET_VAR_X, 0) X(GET_VAR_Y, 0) X(GET_VAL_X, 0) X(GET_VAL_Y, 0) X(GET_CONST, 1) X(GET_LIST, 0) X(GET_STR, 1) \
  X(UNI_VAR_X, 0) X(UNI_VAR_Y, 0) X(UNI_VAL_X, 0) X(UNI_VAL_Y, 0) X(UNI_CONST, 1) X(UNI_VOID, 0) \
  X(PUT_VAR_X, 0) X(PUT_VAR_Y, 0) X(PUT_VAL_Y, 0) X(PUT_CONST, 1) X(BUILD, -1) \
  X(ALLOCATE, 0) X(DEALLOCATE, 0) X(CALL, 3) X(EXECUTE, 1) X(PROCEED, 0) X(FAIL, 0) \
  X(GET_LEVEL, 0) X(CUT_Y, 0) X(NECK_CUT, 0) X(SOFTCUT, 0) X(TRY_OR, 1) X(TRUST_OR, 2) X(JUMP, 1) \
  X(WAKE, 3) X(AR2, -2) X(AR1, 0) X(AREVAL, 0) X(CMP, -3) X(TEST, 1) X(HALT, 0) X(WAKE_RESUME, 0) X(CATCH_EXIT, 0) X(RESET_EXIT, 0)
enum {
#define X(n, k) OP_##n,
  OPS(X)
#undef X
  OP_COUNT
};
enum { T_VAR, T_NONVAR, T_ATOM, T_INTEGER, T_FLOAT, T_NUMBER, T_ATOMIC, T_COMPOUND, T_CALLABLE, T_EQ, T_NE, T_LT, T_LE, T_GT, T_GE };
#define INS(op, a, b, c) ((W)(op) | ((W)(a) << 8) | ((W)(b) << 24) | ((W)(c) << 40))
#define IA(w) ((uint32_t)((w) >> 8) & 0xFFFF)
#define IB(w) ((uint32_t)((w) >> 24) & 0xFFFF)
#define IC(w) ((uint32_t)((w) >> 40) & 0xFFFF)
#define ID(w) ((uint32_t)((w) >> 56))
/* template variables inside BUILD */
#define TV(reg, y, first, isvoid) MKVARI((W)(reg) | (W)(y) << 20 | (W)(first) << 21 | (W)(isvoid) << 22)
#define TV_REG(w) ((uint32_t)BOXN(w) & 0xFFFFF)
#define TV_Y(w) ((BOXN(w) >> 20) & 1)
#define TV_FIRST(w) ((BOXN(w) >> 21) & 1)
#define TV_VOID(w) ((BOXN(w) >> 22) & 1)
#define EXTMASK ((W)1 << 63)
#define CALL_META(cp) ((cp)[-2])
#define META_TRIM(m) ((uint32_t)((m) & 0xFFFF))
#define META_BACK(m) ((size_t)((m) >> 16))
#endif
